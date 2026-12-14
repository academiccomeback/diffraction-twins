import Diffraction.Recovery.Spectrum
import Diffraction.Algebra

/-!
# Theorem 8. Real centrosymmetric references

The vector `c` is **twice** the center. The box need not have an integer center.
No nonvanishing assumption at individual frequencies is used.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery
open AddMonoidAlgebra Finset

variable {D : Type*} {a b s t : Mask D} {c : Site D}

def reflect (c : Site D) (a : Mask D) : Mask D := single c 1 * invert a

@[simp] theorem reflect_coeff (c x : Site D) (a : Mask D) :
    (reflect c a).coeff x = a.coeff (c-x) := by
  rw [reflect, coeff_single_mul_apply, one_mul, invert_coeff, neg_add, neg_neg, sub_eq_add_neg]

theorem reflect_add (c : Site D) (a b : Mask D) :
    reflect c (a+b) = reflect c a + reflect c b := by
  rw [reflect, map_add, mul_add]
  rfl

theorem reflect_sub (c : Site D) (a b : Mask D) :
    reflect c (a-b) = reflect c a - reflect c b := by
  rw [reflect, map_sub, mul_sub]
  rfl

theorem reflect_fixed (hc : ∀ x, t.coeff x = t.coeff (c-x)) : reflect c t = t := by
  apply AddMonoidAlgebra.ext
  ext x
  rw [reflect_coeff, ← hc x]

theorem reflect_product (c : Site D) (a : Mask D) :
    a * reflect c a = single c 1 * correlation a := by
  rw [reflect, correlation, mul_left_comm]

variable [Fintype D]

theorem product_eq_of_power (c : Site D) (h : ∀ k, power a k = power b k) :
    a * reflect c a = b * reflect c b := by
  rw [reflect_product, reflect_product, power_eq_iff.mp h]

/-- Theorem 8, with a nonzero real finite reference symmetric about `c / 2`.
The remaining alternative is central inversion about that very center. -/
theorem theorem8 (ht : t ≠ 0) (hc : ∀ x, t.coeff x = t.coeff (c-x))
    (h : ∀ k, power a k = power b k)
    (h' : ∀ k, power (a+t) k = power (b+t) k) :
    a = b ∨ ∀ x, a.coeff x = b.coeff (c-x) := by
  have hprod := product_eq_of_power c h'
  rw [reflect_add, reflect_add, reflect_fixed hc] at hprod
  rcases Diffraction.reference_rigidity ht (product_eq_of_power c h) hprod with he | he
  · exact Or.inl he
  · exact Or.inr fun x => by rw [he, reflect_coeff]

/-- The complementary masks inside the common full box `t` have the
same rigidity, including boxes with half-integer centers. -/
theorem complement (ht : t ≠ 0) (hc : ∀ x, t.coeff x = t.coeff (c-x))
    (h : ∀ k, power a k = power b k)
    (h' : ∀ k, power (t-a) k = power (t-b) k) :
    a = b ∨ ∀ x, a.coeff x = b.coeff (c-x) := by
  have hprod := product_eq_of_power c h'
  rw [reflect_sub, reflect_sub, reflect_fixed hc] at hprod
  rcases Diffraction.complement_rigidity ht (product_eq_of_power c h) hprod with he | he
  · exact Or.inl he
  · exact Or.inr fun x => by rw [he, reflect_coeff]

/-- Three measurements, using two independent known references, remove
even the inversion ambiguity. -/
theorem two_references (hd : s * invert t - t * invert s ≠ 0)
    (h : ∀ k, power a k = power b k)
    (hs : ∀ k, power (a+s) k = power (b+s) k)
    (ht : ∀ k, power (a+t) k = power (b+t) k) : a = b := by
  have hs' := power_eq_iff.mp hs
  have ht' := power_eq_iff.mp ht
  simp only [correlation, map_add] at hs' ht'
  exact Diffraction.two_references hd (power_eq_iff.mp h) hs' ht'

/-- A nonzero point reference is symmetric around itself. -/
theorem point_reference {o : Site D} {r : ℝ} (hr : r ≠ 0)
    (h : ∀ k, power a k = power b k)
    (h' : ∀ k, power (a+single o r) k = power (b+single o r) k) :
    a = b ∨ ∀ x, a.coeff x = b.coeff (o+o-x) := by
  classical
  apply theorem8 (t := single o r) _ _ h h'
  · simpa using hr
  · intro x
    have he : o = o+o-x ↔ o = x := by
      rw [eq_sub_iff_add_eq, add_right_inj, eq_comm]
    simp only [coeff_single, Finsupp.single_apply, he]

/-- If the full known support lies strictly on one side of the reference,
the reflected alternative is impossible (unless the masks are empty). -/
theorem external_point {o : Site D} {r : ℝ} (hr : r ≠ 0) (i : D)
    (ha : ∀ x, a.coeff x ≠ 0 → o i < x i)
    (hb : ∀ x, b.coeff x ≠ 0 → o i < x i)
    (h : ∀ k, power a k = power b k)
    (h' : ∀ k, power (a+single o r) k = power (b+single o r) k) :
    a = b := by
  rcases point_reference hr h h' with he | he
  · exact he
  apply AddMonoidAlgebra.ext
  ext x
  have hzero (y : Site D) : a.coeff y = 0 := by
    by_contra hn
    have h₁ := ha y hn
    rw [he] at hn
    have h₂ := hb (o+o-y) hn
    simp only [Pi.sub_apply, Pi.add_apply] at h₂
    omega
  have hz := hzero (o+o-x)
  rw [he, sub_sub_cancel] at hz
  exact (hzero x).trans hz.symm

end Diffraction.Recovery
