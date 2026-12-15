import Diffraction.Recovery.VolumeLine

/-!
# Residual bound for a finite volume solve

Summing by parts in each row and column gives the exact energy expansion.
The horizontal Poincaré inequality bounds the squared voltage error by the
quadratic remainder. Completing a square gives a rigorous lower bound on
the discrete minimum for *any* proposed field, without a convergence or
floating-point assumption.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Volume
open Finset

def row (u : Sheet) (j : ℕ) : Line := fun i => u i j

structure Grid where
  w : ℕ
  h : ℕ
  x : ℕ → Line
  y : ℕ → Line

namespace Grid

/-- The two transverse edges are insulated. -/
structure Valid (t : Grid) (c : ℝ) : Prop where
  width : 0 < t.w
  pos : 0 < c
  horizontal : ∀ j < t.h, ∀ k ≤ t.w, c ≤ t.x j k
  vertical : ∀ i < t.w, ∀ k ≤ t.h, 0 ≤ t.y i k
  start : ∀ i < t.w, t.y i 0 = 0
  stop : ∀ i < t.w, t.y i t.h = 0

def energy (t : Grid) (u : Sheet) : ℝ :=
  (∑ j ∈ range t.h, lineEnergy t.w 1 (t.x j) (row u j)) +
  (∑ i ∈ range t.w, lineEnergy t.h 0 (t.y i) (u i))

def residual (t : Grid) (b : ℝ) (u : Sheet) : Sheet := fun i j =>
  balance t.w b (t.x j) (row u j) i + balance t.h 0 (t.y i) (u i) j

def leftCurrent (t : Grid) (u : Sheet) :=
  ∑ j ∈ range t.h, flow t.w 1 (t.x j) (row u j) 0

def rightCurrent (t : Grid) (u : Sheet) :=
  ∑ j ∈ range t.h, flow t.w 1 (t.x j) (row u j) t.w

def harmonic (t : Grid) (u : Sheet) : Prop :=
  ∀ i < t.w, ∀ j < t.h, t.residual 1 u i j = 0

def conductance (t : Grid) := sInf (Set.range t.energy)

def normSq (t : Grid) (u : Sheet) := ∑ j ∈ range t.h, ∑ i ∈ range t.w, u i j ^ 2

def pairing (t : Grid) (u v : Sheet) :=
  ∑ j ∈ range t.h, ∑ i ∈ range t.w, u i j * v i j

variable {t : Grid} {c : ℝ} {u v : Sheet}

theorem pairing_residual (t : Grid) (u v : Sheet) :
    t.pairing (t.residual 1 u) v =
      (∑ j ∈ range t.h, ∑ i ∈ range t.w, balance t.w 1 (t.x j) (row u j) i * row v j i) +
      (∑ i ∈ range t.w, ∑ j ∈ range t.h, balance t.h 0 (t.y i) (u i) j * v i j) := by
  simp only [pairing,residual,row,add_mul,sum_add_distrib]
  rw [sum_comm (s := range t.h) (t := range t.w)
    (f := fun j i => balance t.h 0 (t.y i) (u i) j * v i j)]

theorem harmonic.pairing_zero (hu : t.harmonic u) (v : Sheet) :
    t.pairing (t.residual 1 u) v = 0 := by
  exact sum_eq_zero fun j hj => sum_eq_zero fun i hi =>
    by rw [hu _ (mem_range.mp hi) _ (mem_range.mp hj),zero_mul]

theorem energy_current (t : Grid) (u : Sheet) :
    t.energy u = t.rightCurrent u + t.pairing (t.residual 1 u) u := by
  simp only [energy, line_energy_current,mul_one,mul_zero,zero_add,sum_add_distrib,
    rightCurrent,pairing_residual,add_assoc]

theorem Valid.current_balance (ht : t.Valid c) (u : Sheet) :
    t.pairing (t.residual 1 u) (fun _ _ => 1) = t.leftCurrent u - t.rightCurrent u := by
  have h (n : ℕ) (b : ℝ) (a u : Line) :
      ∑ i ∈ range n, balance n b a u i = flow n b a u 0 - flow n b a u n := by
    unfold balance
    rw [← neg_sub,← sum_range_sub,← sum_neg_distrib]
    simp only [neg_sub]
  simp only [pairing_residual,row,mul_one,h]
  have hz : ∑ i ∈ range t.w, (flow t.h 0 (t.y i) (u i) 0 -
      flow t.h 0 (t.y i) (u i) t.h) = 0 := by
    exact sum_eq_zero fun i hi => by simp [flow,ht.start i (mem_range.mp hi),
      ht.stop i (mem_range.mp hi)]
  rw [hz,add_zero,sum_sub_distrib]
  rfl

theorem Valid.energy_nonneg (ht : t.Valid c) (u : Sheet) : 0 ≤ t.energy u :=
  add_nonneg (sum_nonneg fun j hj => line_energy_nonneg
    (fun k hk => ht.pos.le.trans (ht.horizontal j (mem_range.mp hj) k hk)) _ _)
    (sum_nonneg fun i hi => line_energy_nonneg (ht.vertical i (mem_range.mp hi)) _ _)

theorem Valid.conductance_le (ht : t.Valid c) (u : Sheet) : t.conductance ≤ t.energy u := by
  refine csInf_le ?_ ⟨u,rfl⟩
  exact ⟨0,by rintro _ ⟨v,rfl⟩; exact ht.energy_nonneg v⟩

theorem le_conductance {x : ℝ} (hx : ∀ v, x ≤ t.energy v) : x ≤ t.conductance := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨u,rfl⟩
  exact hx u

theorem Valid.factor_pos (ht : t.Valid c) : 0 < (t.w:ℝ)^2 / c := by
  have := ht.width
  exact div_pos (by positivity) ht.pos

theorem Valid.coercive (ht : t.Valid c) (u v : Sheet) :
    t.normSq (v-u) ≤ (t.w:ℝ)^2 / c *
      (t.energy v - t.energy u - 2*t.pairing (t.residual 1 u) (v-u)) := by
  let X := ∑ j ∈ range t.h, remainder t.w 1 (t.x j) (row u j) (row v j)
  let Y := ∑ i ∈ range t.w, remainder t.h 0 (t.y i) (u i) (v i)
  have eq : t.energy v - t.energy u - 2*t.pairing (t.residual 1 u) (v-u) = X+Y := by
    simp only [energy,pairing_residual,X,Y,tangent,sum_sub_distrib,← mul_sum,
      row,Pi.sub_apply]
    ring
  have hy : 0 ≤ Y := sum_nonneg fun i hi =>
    remainder_nonneg (ht.vertical i (mem_range.mp hi)) _ _ _
  rw [eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) ht.factor_pos.le)
  unfold X
  rw [mul_sum]
  exact sum_le_sum fun j hj => line_poincare ht.pos
    (ht.horizontal j (mem_range.mp hj)) 1 (row u j) (row v j)

theorem norm_nonneg (t : Grid) (v : Sheet) : 0 ≤ t.normSq v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem square_complete (t : Grid) (k : ℝ) (r e : Sheet) :
    0 ≤ t.normSq e + 2*k*t.pairing r e + k^2*t.normSq r := by
  have h := t.norm_nonneg (e+k • r)
  simp only [normSq,pairing,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum] at h ⊢
  apply h.trans
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact le_of_eq (by ring)

theorem Valid.conductance_lower (ht : t.Valid c) (u : Sheet) :
    t.energy u - ((t.w:ℝ)^2 / c)*t.normSq (t.residual 1 u) ≤ t.conductance := by
  apply le_conductance
  intro v
  let k := (t.w:ℝ)^2 / c
  have hk : 0 < k := ht.factor_pos
  have h₁ := t.square_complete k (t.residual 1 u) (v-u)
  have h₂ : t.normSq (v-u) ≤ k*(t.energy v-t.energy u-2*t.pairing (t.residual 1 u) (v-u)) :=
    ht.coercive u v
  apply (mul_le_mul_iff_right₀ hk).mp
  change k*(t.energy u - k*t.normSq (t.residual 1 u)) ≤ k*t.energy v
  linarith

theorem Valid.exact (ht : t.Valid c) (hu : t.harmonic u) :
    t.conductance = t.energy u ∧ t.energy u = t.leftCurrent u ∧
    t.energy u = t.rightCurrent u := by
  have hz : t.normSq (t.residual 1 u) = 0 := by
    exact sum_eq_zero fun j hj => sum_eq_zero fun i hi => by
      rw [hu _ (mem_range.mp hi) _ (mem_range.mp hj)]
      norm_num
  have he : t.energy u = t.rightCurrent u := by
    rw [energy_current,hu.pairing_zero,add_zero]
  have hcur := ht.current_balance u
  rw [hu.pairing_zero] at hcur
  refine ⟨le_antisymm (ht.conductance_le u) ?_,by linarith,he⟩
  simpa only [hz,mul_zero,sub_zero] using ht.conductance_lower u

end Grid
end Diffraction.Volume

