import Diffraction.Recovery.VolumeGrid

/-!
# The discrete Dirichlet problem is solvable

The homogeneous residual map on internal node voltages has trivial
kernel by the Poincaré estimate. It is therefore onto. This gives a
solution for the prescribed electrode data, with a unique internal
voltage at every node.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Volume
open Finset

theorem voltage_add (n : ℕ) (b d : ℝ) (u v : Line) (k : ℕ) :
    voltage n (b+d) (u+v) k = voltage n b u k + voltage n d v k := by
  unfold voltage
  split_ifs <;> simp

theorem voltage_smul (n : ℕ) (b c : ℝ) (u : Line) (k : ℕ) :
    voltage n (c*b) (c • u) k = c*voltage n b u k := by
  unfold voltage
  split_ifs <;> simp

theorem balance_add (n : ℕ) (b d : ℝ) (a u v : Line) (i : ℕ) :
    balance n (b+d) a (u+v) i = balance n b a u i + balance n d a v i := by
  simp only [balance,flow,grad,voltage_add]
  ring

theorem balance_smul (n : ℕ) (b c : ℝ) (a u : Line) (i : ℕ) :
    balance n (c*b) a (c • u) i = c*balance n b a u i := by
  simp only [balance,flow,grad,voltage_smul]
  ring

namespace Grid
variable {t : Grid} {c : ℝ} {u v : Sheet}

theorem residual_add (t : Grid) (b d : ℝ) (u v : Sheet) (i j : ℕ) :
    t.residual (b+d) (u+v) i j = t.residual b u i j + t.residual d v i j := by
  have hy := balance_add t.h 0 0 (t.y i) (u i) (v i) j
  rw [add_zero] at hy
  simp only [residual,show row (u+v) j = row u j + row v j from rfl,Pi.add_apply,
    balance_add,hy]
  ring

theorem residual_smul (t : Grid) (b c : ℝ) (u : Sheet) (i j : ℕ) :
    t.residual (c*b) (c • u) i j = c*t.residual b u i j := by
  have hy := balance_smul t.h 0 c (t.y i) (u i) j
  rw [mul_zero] at hy
  simp only [residual,show row (c • u) j = c • row u j from rfl,Pi.smul_apply,
    balance_smul,hy,mul_add]

theorem Valid.unique (ht : t.Valid c)
    (h : ∀ i < t.w, ∀ j < t.h, t.residual 1 u i j = t.residual 1 v i j) :
    ∀ i < t.w, ∀ j < t.h, u i j = v i j := by
  have hp : t.pairing (t.residual 1 v) (u-v) = -t.pairing (t.residual 1 u) (v-u) := by
    simp only [pairing,← sum_neg_distrib,Pi.sub_apply]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    rw [h _ (mem_range.mp hi) _ (mem_range.mp hj)]
    ring
  have h₁ := ht.coercive u v
  have h₂ := ht.coercive v u
  rw [hp] at h₂
  have hz : t.normSq (v-u) = 0 := by
    linarith [norm_nonneg t (u-v),norm_nonneg t (v-u)]
  intro i hi j hj
  have hrow := (sum_eq_zero_iff_of_nonneg (fun _ _ =>
    sum_nonneg (fun _ _ => sq_nonneg _))).mp hz j (mem_range.mpr hj)
  have he := (sum_eq_zero_iff_of_nonneg (fun _ _ =>
    sq_nonneg _)).mp hrow i (mem_range.mpr hi)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp he)).symm

abbrev Internal (t : Grid) := Fin t.w → Fin t.h → ℝ

def extend (t : Grid) (u : t.Internal) : Sheet := fun i j =>
  if hi : i < t.w then if hj : j < t.h then u ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

theorem extend_add (t : Grid) (u v : t.Internal) : t.extend (u+v) = t.extend u + t.extend v := by
  funext i j
  simp only [extend,Pi.add_apply]
  split_ifs <;> simp

theorem extend_smul (t : Grid) (c : ℝ) (u : t.Internal) :
    t.extend (c • u) = c • t.extend u := by
  funext i j
  simp only [extend,Pi.smul_apply]
  split_ifs <;> simp

def operator (t : Grid) : t.Internal →ₗ[ℝ] t.Internal where
  toFun u i j := t.residual 0 (t.extend u) i j
  map_add' u v := by
    funext i j
    simpa only [extend_add,Pi.add_apply,add_zero] using
      t.residual_add 0 0 (t.extend u) (t.extend v) i j
  map_smul' c u := by
    funext i j
    simpa only [extend_smul,Pi.smul_apply,mul_zero,smul_eq_mul,RingHom.id_apply] using
      t.residual_smul 0 c (t.extend u) i j

theorem residual_one (t : Grid) (u : Sheet) (i j : ℕ) :
    t.residual 1 u i j = t.residual 0 u i j + t.residual 1 0 i j := by
  simpa only [zero_add,add_zero] using t.residual_add 0 1 u 0 i j

theorem Valid.injective (ht : t.Valid c) : Function.Injective t.operator := by
  intro u v he
  have hh : ∀ i < t.w, ∀ j < t.h,
      t.residual 1 (t.extend u) i j = t.residual 1 (t.extend v) i j := by
    intro i hi j hj
    rw [residual_one,residual_one t (t.extend v)]
    exact congrArg (fun x => x + t.residual 1 0 i j)
      (congrFun (congrFun he ⟨i,hi⟩) ⟨j,hj⟩)
  funext i j
  simpa only [extend,dif_pos i.isLt,dif_pos j.isLt] using ht.unique hh i i.isLt j j.isLt

theorem Valid.solve (ht : t.Valid c) : ∃ u, t.harmonic u := by
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective ht.injective
    (fun i j => -t.residual 1 0 i j)
  refine ⟨t.extend v, ?_⟩
  intro i hi j hj
  have he : t.residual 0 (t.extend v) i j = -t.residual 1 0 i j :=
    congrFun (congrFun hv ⟨i,hi⟩) ⟨j,hj⟩
  rw [residual_one,he,neg_add_cancel]

/-- The infimum is a minimum, attained at the unique internal solution
of Kirchhoff's equations. Both electrode currents equal that minimum. -/
theorem Valid.minimum_current (ht : t.Valid c) :
    ∃ u, t.harmonic u ∧ t.conductance = t.energy u ∧
      t.energy u = t.leftCurrent u ∧ t.energy u = t.rightCurrent u ∧
      (∀ v, t.energy u ≤ t.energy v) ∧
      ∀ v, t.harmonic v → ∀ i < t.w, ∀ j < t.h, u i j = v i j := by
  obtain ⟨u,hu⟩ := ht.solve
  obtain ⟨he,hl,hr⟩ := ht.exact hu
  exact ⟨u,hu,he,hl,hr,fun v => he ▸ ht.conductance_le v,fun v hv =>
    ht.unique fun i hi j hj => (hu i hi j hj).trans (hv i hi j hj).symm⟩

end Grid
end Diffraction.Volume

