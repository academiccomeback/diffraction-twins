import Diffraction.Recovery.Reference

/-!
# Theorem 2. Single edits determine a mask up to a translation or inversion

The two edited sites are arbitrary lattice points. The equality
at lag zero forces even the *sign* of the two changes to agree.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery
open AddMonoidAlgebra

variable {D : Type*} {a b : Mask D}

def editSign (a : Mask D) (x : Site D) : ℝ := 1 - 2 * a.coeff x

def toggle (a : Mask D) (x : Site D) : Mask D := a + single x (editSign a x)

theorem toggle_at (a : Mask D) (x : Site D) :
    (toggle a x).coeff x = 1 - a.coeff x := by
  rw [toggle, coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_eq_same, editSign]
  ring

theorem toggle_away (a : Mask D) {x y : Site D} (h : y ≠ x) :
    (toggle a x).coeff y = a.coeff y := by
  rw [toggle, coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_eq_of_ne h, add_zero]

theorem Binary.toggle (ha : Binary a) (x : Site D) :
    Binary (toggle a x) := by
  intro z
  by_cases he : z = x
  · subst z
    rw [toggle_at]
    rcases ha x with h | h <;> simp [h]
  rw [toggle_away a he]
  exact ha z

theorem Binary.editSign_ne_zero (ha : Binary a) (x : Site D) : editSign a x ≠ 0 := by
  rcases ha x with h | h <;> norm_num [editSign, h]

theorem correlation_toggle_zero (a : Mask D) (x : Site D) :
    (correlation (toggle a x)).coeff 0 = (correlation a).coeff 0 + editSign a x := by
  rw [correlation, toggle, map_add, invert_single, add_mul, mul_add, mul_add,
    coeff_add, Finsupp.add_apply, coeff_add, Finsupp.add_apply,
    coeff_add, Finsupp.add_apply, coeff_mul_single_apply, coeff_single_mul_apply,
    coeff_single_mul_apply, invert_coeff, coeff_single, add_zero, zero_add,
    neg_neg, Finsupp.single_eq_same, correlation, editSign]
  ring

/-- Shift the given edit location to the origin. -/
def recenter (a : Mask D) (x : Site D) : Mask D := single (-x) 1 * a

@[simp] theorem recenter_coeff (a : Mask D) (x z : Site D) :
    (recenter a x).coeff z = a.coeff (x+z) := by
  rw [recenter, coeff_single_mul_apply, one_mul, neg_neg]

theorem recenter_correlation (a : Mask D) (x : Site D) :
    correlation (recenter a x) = correlation a := by
  rw [correlation, recenter, map_mul, invert_single, neg_neg, mul_mul_mul_comm,
    single_mul_single, neg_add_cancel, one_mul, ← one_def, one_mul, correlation]

theorem recenter_toggle (a : Mask D) (x : Site D) :
    recenter (toggle a x) x = recenter a x + single 0 (editSign a x) := by
  rw [recenter, toggle, mul_add, single_mul_single, neg_add_cancel, one_mul]
  rfl

variable [Fintype D]

theorem same_edit_sign (x y : Site D)
    (h : ∀ k, power a k = power b k)
    (h' : ∀ k, power (toggle a x) k = power (toggle b y) k) :
    editSign a x = editSign b y := by
  have he := congrArg (fun p : Mask D => p.coeff 0) (power_eq_iff.mp h')
  rw [correlation_toggle_zero, correlation_toggle_zero, power_eq_iff.mp h] at he
  exact add_left_cancel he

/-- Theorem 2, in any finite dimension. The two coordinate formulas
translate the edit locations together, with or without inversion. -/
theorem theorem2 (ha : Binary a) (_hb : Binary b) (x y : Site D)
    (h : ∀ k, power a k = power b k)
    (h' : ∀ k, power (toggle a x) k = power (toggle b y) k) :
    (∀ z, a.coeff z = b.coeff (z+(y-x))) ∨
    (∀ z, a.coeff z = b.coeff (x+y-z)) := by
  have hh : ∀ k, power (recenter a x) k = power (recenter b y) k := by
    rw [power_eq_iff, recenter_correlation, recenter_correlation, power_eq_iff.mp h]
  have he : ∀ k, power (recenter (toggle a x) x) k = power (recenter (toggle b y) y) k := by
    rw [power_eq_iff, recenter_correlation, recenter_correlation, power_eq_iff.mp h']
  rw [recenter_toggle, recenter_toggle, ← same_edit_sign x y h h'] at he
  rcases point_reference (ha.editSign_ne_zero x) hh he with hpos | hneg
  · left
    intro z
    have hz := congrArg (fun p : Mask D => p.coeff (z-x)) hpos
    rw [recenter_coeff, recenter_coeff, show x+(z-x) = z by abel,
      show y+(z-x) = z+(y-x) by abel] at hz
    exact hz
  · right
    intro z
    have hz := hneg (z-x)
    rw [recenter_coeff, recenter_coeff, show x+(z-x) = z by abel,
      show y+(0+0-(z-x)) = x+y-z by abel] at hz
    exact hz

end Diffraction.Recovery
