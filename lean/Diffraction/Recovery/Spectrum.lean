import Diffraction.General.FourierBasic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Diffraction in arbitrary finite dimension

The site lattice is `D → ℤ`, with one coordinate for each member of the
finite type `D`. Coefficients are real, so a reference can be an arbitrary
finite signed field. Binary masks form the special case of zeros and ones.

The amplitudes distinguish all finite coefficient arrays. To see this, the
frequencies form an additive group. Each site supplies a character on this
group, and distinct sites give distinct characters.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery
open AddMonoidAlgebra Finset
open scoped Real ComplexConjugate

abbrev Site (D : Type*) := D → ℤ
abbrev Frequency (D : Type*) := D → ℝ
abbrev Mask (D : Type*) := AddMonoidAlgebra ℝ (Site D)

variable {D : Type*}

def Binary (a : Mask D) : Prop := ∀ x, a.coeff x = 0 ∨ a.coeff x = 1

/-- Reversal about zero. -/
def invert : Mask D →+* Mask D :=
  mapDomainRingHom ℝ (AddEquiv.neg (Site D)).toAddMonoidHom

@[simp] theorem invert_coeff (a : Mask D) (x : Site D) :
    (invert a).coeff x = a.coeff (-x) := by
  change (Finsupp.mapDomain (fun z : Site D => -z) a.coeff) x = _
  simpa using Finsupp.mapDomain_apply (f := fun z : Site D => -z) neg_injective a.coeff (-x)

@[simp] theorem invert_single (x : Site D) (t : ℝ) :
    invert (single x t) = single (-x) t := by simp [invert]

def correlation (a : Mask D) := a * invert a

variable [Fintype D]

/-- The phase factor `exp(2πi k·x)`, for a real frequency vector `k`. -/
def phasor (k : Frequency D) (x : Site D) : ℂ :=
  Complex.exp (2 * π * Complex.I * (∑ i, (k i : ℂ) * x i))

theorem phasor_add (k : Frequency D) (x y : Site D) :
    phasor k (x+y) = phasor k x * phasor k y := by
  simp only [phasor, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib, Complex.exp_add]

theorem phasor_neg (k : Frequency D) (x : Site D) : phasor k (-x) = conj (phasor k x) := by
  simp [phasor, ← Complex.exp_conj, map_ofNat]

private def variablePhase (k : Frequency D) : Multiplicative (Site D) →* ℂ where
  toFun x := phasor k x.toAdd
  map_one' := by change phasor k 0 = 1; simp [phasor]
  map_mul' x y := phasor_add k x.toAdd y.toAdd

private def character (x : Site D) : Multiplicative (Frequency D) →* ℂ where
  toFun k := phasor k.toAdd x
  map_one' := by change phasor 0 x = 1; simp [phasor]
  map_mul' k l := by
    change phasor (k.toAdd + l.toAdd) x = phasor k.toAdd x * phasor l.toAdd x
    simp only [phasor, Pi.add_apply, Complex.ofReal_add, add_mul,
      sum_add_distrib, mul_add, Complex.exp_add]

private theorem half_turn (z : ℂ) (hz : z ≠ 0) :
    Complex.exp (2 * π * Complex.I * (1 / (2*z) * z)) = -1 := by
  have he : 2 * π * Complex.I * (1 / (2*z) * z) = π * Complex.I := by field_simp
  exact (congrArg Complex.exp he).trans Complex.exp_pi_mul_I

private theorem distinguish (x : Site D) (i : D) (hi : x i ≠ 0) :
    ∃ k : Frequency D, phasor k x = -1 := by
  classical
  let k : Frequency D := fun j => if i = j then 1 / (2 * (x i : ℝ)) else 0
  refine ⟨k, ?_⟩
  unfold phasor
  rw [sum_eq_single i]
  · simp only [k, if_pos rfl, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    exact half_turn (x i) (by exact_mod_cast hi)
  · intro j _ hji
    simp [k, Ne.symm hji]
  · simp

private theorem character_injective : Function.Injective (character (D := D)) := by
  intro x y he
  funext i
  by_contra hne
  obtain ⟨k, hk⟩ := distinguish (x-y) i (sub_ne_zero.mpr hne)
  have hphase : phasor k x = phasor k y := DFunLike.congr_fun he (Multiplicative.ofAdd k)
  have h1 : phasor k (x-y) = 1 := by
    have hne' : phasor k y ≠ 0 := Complex.exp_ne_zero _
    apply mul_right_cancel₀ hne'
    rw [← phasor_add, sub_add_cancel, one_mul, hphase]
  have : (1 : ℂ) = -1 := h1.symm.trans hk
  norm_num at this

/-- Optical amplitude, as a ring homomorphism at a fixed frequency. -/
def evaluate (k : Frequency D) : Mask D →+* ℂ :=
  liftNCRingHom Complex.ofRealHom (variablePhase k) (fun _ _ => Commute.all _ _)

theorem evaluate_sum (k : Frequency D) (a : Mask D) :
    evaluate k a = ∑ x ∈ a.coeff.support, (a.coeff x : ℂ) * phasor k x := rfl

@[simp] theorem evaluate_single (k : Frequency D) (x : Site D) (t : ℝ) :
    evaluate k (single x t) = (t : ℂ) * phasor k x := by
  rw [evaluate, liftNCRingHom_single]
  rfl

@[simp] theorem evaluate_invert (k : Frequency D) (a : Mask D) :
    evaluate k (invert a) = conj (evaluate k a) := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ iha ihb => simp only [map_add, iha, ihb]
  | single x t => simp only [invert_single, evaluate_single, phasor_neg, map_mul, Complex.conj_ofReal]

theorem evaluate_zero {a : Mask D} (h : ∀ k, evaluate k a = 0) : a = 0 := by
  have hlin := (linearIndependent_monoidHom (Multiplicative (Frequency D)) ℂ).comp
    character character_injective
  have hf : ∑ x ∈ a.coeff.support, (a.coeff x : ℂ) • (character x : Multiplicative (Frequency D) → ℂ)
      = 0 := by
    funext k
    rw [Finset.sum_apply]
    exact h k.toAdd
  apply AddMonoidAlgebra.ext
  ext x
  by_cases hx : x ∈ a.coeff.support
  · have hx' := linearIndependent_iff'.mp hlin a.coeff.support
      (fun y => (a.coeff y : ℂ)) hf x hx
    exact Complex.ofReal_eq_zero.mp hx'
  exact Finsupp.notMem_support_iff.mp hx

/-- Intensity in the real-coefficient model. -/
def power (a : Mask D) (k : Frequency D) : ℝ := ‖evaluate k a‖ ^ 2

theorem evaluate_correlation (k : Frequency D) (a : Mask D) :
    evaluate k (correlation a) = (power a k : ℂ) := by
  rw [correlation, map_mul, evaluate_invert, Complex.mul_conj, power, Complex.sq_norm]

/-- The complete physical data determine exactly the autocorrelation,
in any finite dimension and for all real and signed coefficients. -/
theorem power_eq_iff {a b : Mask D} :
    (∀ k, power a k = power b k) ↔ correlation a = correlation b := by
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply evaluate_zero
    intro k
    rw [map_sub, evaluate_correlation, evaluate_correlation, h, sub_self]
  · intro he k
    apply Complex.ofReal_injective
    rw [← evaluate_correlation, ← evaluate_correlation, he]

end Diffraction.Recovery
