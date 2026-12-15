import Diffraction.Recovery.Crossing
import Mathlib.Data.ZMod.Basic

/-!
# Periodic and finite boundary conventions

Integer shifts of frequency leave a finite mask's amplitude unchanged.
Periodizing the *sites* is a different operation. The cyclic
autocorrelation then sums over all finite lags with the same residue.
The identities are valid for signed real weights in arbitrary dimension.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery
open AddMonoidAlgebra Finset
open scoped Real

variable {D : Type*}

section Frequency

variable [Fintype D]

theorem phasor_periodic (k : Frequency D) (n x : Site D) :
    phasor (fun i => k i + n i) x = phasor k x := by
  simp only [phasor, Complex.ofReal_add, Complex.ofReal_intCast, add_mul,
    sum_add_distrib,mul_add,Complex.exp_add]
  have e : (∑ i, (n i:ℂ)*x i) = ((∑ i, n i*x i : ℤ):ℂ) := by push_cast; rfl
  rw [e,mul_comm (2 * π * Complex.I) (↑(∑ i, n i * x i) : ℂ),
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I,one_zpow,mul_one]

theorem evaluate_periodic (k : Frequency D) (n : Site D) (a : Mask D) :
    evaluate (fun i => k i + n i) a = evaluate k a := by
  simp only [evaluate_sum,phasor_periodic]

theorem power_periodic (k : Frequency D) (n : Site D) (a : Mask D) :
    power a (fun i => k i + n i) = power a k := by
  rw [power,power,evaluate_periodic]

end Frequency

namespace Periodic

abbrev Cell (w : D → ℕ) := ∀ i, ZMod (w i)
abbrev Array (w : D → ℕ) := AddMonoidAlgebra ℝ (Cell w)

def residue (w : D → ℕ) : Site D →+ Cell w where
  toFun x i := x i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

def wrap (w : D → ℕ) : Mask D →+* Array w := mapDomainRingHom ℝ (residue w)

def reverse (w : D → ℕ) : Array w →+* Array w :=
  mapDomainRingHom ℝ (AddEquiv.neg (Cell w)).toAddMonoidHom

def cyclic (w : D → ℕ) (a : Mask D) := wrap w a * reverse w (wrap w a)

@[simp] theorem wrap_single (w : D → ℕ) (x : Site D) (c : ℝ) :
    wrap w (single x c) = single (residue w x) c := by simp [wrap]

@[simp] theorem reverse_single (w : D → ℕ) (x : Cell w) (c : ℝ) :
    reverse w (single x c) = single (-x) c := by simp [reverse]

theorem wrap_invert (w : D → ℕ) (a : Mask D) :
    wrap w (invert a) = reverse w (wrap w a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ iha ihb => simp only [map_add,iha,ihb]
  | single x c => simp

theorem cyclic_eq (w : D → ℕ) (a : Mask D) :
    cyclic w a = wrap w (correlation a) := by rw [cyclic,correlation,map_mul,wrap_invert]

theorem residue_eq (w : D → ℕ) (x u : Site D) :
    residue w x = residue w u ↔ ∀ i, (w i:ℤ) ∣ x i - u i := by
  rw [eq_comm,funext_iff]
  exact forall_congr' fun i => ZMod.intCast_eq_intCast_iff_dvd_sub (u i) (x i) (w i)

/-- The finite sum at displacement `u` includes each lag differing by
a lattice period once. Outside the support all remaining terms are zero. -/
theorem fold [Fintype D] (w : D → ℕ) (a : Mask D) (u : Site D) :
    (cyclic w a).coeff (residue w u) =
      ∑ x ∈ (correlation a).coeff.support with (∀ i, (w i:ℤ) ∣ x i - u i),
        (correlation a).coeff x := by
  classical
  rw [cyclic_eq]
  change Finsupp.mapDomain (residue w) (correlation a).coeff (residue w u) = _
  rw [Finsupp.mapDomain_apply_eq_sum]
  simp only [residue_eq]

theorem periodic_of_finite {a b : Mask D} (w : D → ℕ) (h : correlation a = correlation b) :
    cyclic w a = cyclic w b := by rw [cyclic_eq,cyclic_eq,h]

theorem periodic_of_homometric [Fintype D] {A B : Routing.Mask D}
    (w : D → ℕ) (h : Routing.Homometric A B) : cyclic w (sites A) = cyclic w (sites B) :=
  periodic_of_finite w (power_eq_iff.mp (sites_power_iff.mpr h))

namespace Three

abbrev point (i : ℤ) : Site (Fin 1) := fun _ => i
def ends (i : ℤ) : Routing.Mask (Fin 1) := {point 0,point i}
abbrev period : Fin 1 → ℕ := fun _ => 3

theorem ends_eq (i : ℤ) (hi : i ≠ 0) :
    sites (ends i) = single (point 0) 1 + single (point i) 1 := by
  have h : point 0 ≠ point i := fun e => hi (congrFun e 0).symm
  simp [sites,ends,h]

/-- In a three-site row, the pair {0,1} and the pair {0,2} agree
after periodization and have unequal ordinary correlations. -/
theorem converse_fails :
    cyclic period (sites (ends 1)) = cyclic period (sites (ends 2)) ∧
    ¬ Routing.Homometric (ends 1) (ends 2) := by
  constructor
  · have h : residue period (point 2) = -residue period (point 1) := by
      funext i
      change ((2:ℤ):ZMod 3) = -((1:ℤ):ZMod 3)
      decide
    have e : residue period (point 0) = 0 := map_zero (residue period)
    simp only [cyclic,ends_eq _ (show (1:ℤ) ≠ 0 from by decide),
      ends_eq _ (show (2:ℤ) ≠ 0 from by decide),map_add,wrap_single,reverse_single,
      e,h,neg_zero,neg_neg]
    exact mul_comm _ _
  intro h
  have := h (point 1)
  have e : Routing.correlation (ends 1) (point 1) ≠
      Routing.correlation (ends 2) (point 1) := by decide +kernel
  exact e this

def wrappedStep (u v : Site (Fin 1)) : Prop :=
  ∃ z, Routing.Face u z ∧ residue period z = residue period v

theorem boundary_changes_crossing :
    ¬ Routing.Cross 0 Routing.Face (point 3) (ends 2) ∧
    Routing.Cross 0 wrappedStep (point 3) (ends 2) := by
  constructor
  · rintro ⟨p,hp,e⟩
    have h : p 0 = 0 := by
      clear e
      induction hp with
      | start _ h => exact h
      | @next p q _ hm ha ih =>
        have h := (Routing.face_corner ha).2 0
        simp only [ends,mem_insert,mem_singleton] at hm
        rcases hm with rfl | rfl
        · rfl
        · change _ ∧ (2:ℤ) ≤ _ at h
          omega
    change p 0 + 1 = 3 at e
    omega
  have ha : Routing.Face (point 0) (point (-1)) := by
    exact ⟨0,Or.inr rfl,fun i hi => (hi (Subsingleton.elim _ _)).elim⟩
  have he : residue period (point (-1)) = residue period (point 2) := by
    funext i
    change ((-1:ℤ):ZMod 3) = ((2:ℤ):ZMod 3)
    decide
  exact ⟨point 2,.next (.start (p := point 0) (by simp [ends]) rfl)
    (by simp [ends]) ⟨point (-1),ha,he⟩,rfl⟩

end Three

end Periodic
end Diffraction.Recovery
