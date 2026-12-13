import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Factor reversal and reference rigidity. The multiplicative involution can
be taken on Laurent polynomials. The statement is up to associates. -/
set_option autoImplicit false
namespace Diffraction

theorem flip_factor {R : Type*} [CommSemiring R] (u ur v vr : R) :
    (u*v)*(ur*vr) = (u*vr)*(ur*v) := by ring

theorem factor_pair {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] (star : R →*₀ R)
    (inv : Function.Involutive star) {a b : R} (ha : a ≠ 0)
    (h : a * star a = b * star b) :
    ∃ u v w, a = u * v ∧ b = u * w ∧ IsRelPrime v w ∧ Associated w (star v) := by
  obtain ⟨v,w,u,cp,ea,eb⟩ := UniqueFactorizationMonoid.exists_reduced_factors a ha b
  refine ⟨u,v,w,ea.symm,eb.symm,cp,?_⟩
  have hu : u ≠ 0 := fun z => ha (by rw [← ea, z, zero_mul])
  have hu' : star u ≠ 0 := fun z => hu ((map_eq_zero_iff star inv.injective).mp z)
  rw [← ea, ← eb, map_mul, map_mul, mul_mul_mul_comm u v, mul_mul_mul_comm u w] at h
  have eq := mul_left_cancel₀ (mul_ne_zero hu hu') h
  have dv : v ∣ star w := cp.dvd_of_dvd_mul_left (eq ▸ dvd_mul_right v (star v))
  have dw : w ∣ star v := cp.symm.dvd_of_dvd_mul_left (eq.symm ▸ dvd_mul_right w (star w))
  have dt := map_dvd star dv
  rw [inv w] at dt
  exact associated_of_dvd_dvd dw dt

/-- Repeating the measurement with a real, centrally symmetric reference
leaves only direct equality or inversion in that same center. -/
theorem reference_rigidity {R : Type*} [CommRing R] [IsDomain R]
    {a ar b br t : R} (ht : t ≠ 0) (h : a*ar = b*br)
    (k : (a+t)*(ar+t) = (b+t)*(br+t)) : a = b ∨ a = br := by
  have eq : t * (a+ar) = t * (b+br) := by linear_combination k - h
  have sum := mul_left_cancel₀ ht eq
  have quad : (a-b)*(a-br) = 0 := by linear_combination a * sum - h
  exact (mul_eq_zero.mp quad).imp sub_eq_zero.mp sub_eq_zero.mp

/-- Complements in the same box constitute such a second measurement. -/
theorem complement_rigidity {R : Type*} [CommRing R] [IsDomain R]
    {a ar b br l : R} (hl : l ≠ 0) (h : a*ar = b*br)
    (k : (l-a)*(l-ar) = (l-b)*(l-br)) : a = b ∨ a = br := by
  apply reference_rigidity (neg_ne_zero.mpr hl) h
  linear_combination k

/-- Three intensities determine a mask when the two chosen references
are linearly independent over the invariant field. -/
theorem two_references {R : Type*} [CommRing R] [IsDomain R]
    {a ar b br s sr t tr : R}
    (hd : s*tr - t*sr ≠ 0) (h : a*ar = b*br)
    (hs : (a+s)*(ar+sr) = (b+s)*(br+sr))
    (ht : (a+t)*(ar+tr) = (b+t)*(br+tr)) : a = b := by
  apply mul_left_cancel₀ hd
  linear_combination s * ht - t * hs + (t-s)*h

#print axioms flip_factor
#print axioms factor_pair
#print axioms reference_rigidity
#print axioms complement_rigidity
#print axioms two_references
end Diffraction
