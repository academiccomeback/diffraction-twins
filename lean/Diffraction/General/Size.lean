import Diffraction.General.Plane
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Pointwise


/-- Summing over a larger finite box adds zeroes. -/
theorem extend_sum {A B : Type*} [Zero A] [AddCommMonoid B]
    (f : A → B) (hf : f 0 = 0) (p : ℤ →₀ A) {s : Finset ℤ} (hs : p.support ⊆ s) :
    ∑ i ∈ p.support, f (p i) = ∑ i ∈ s, f (p i) := by
  refine sum_subset hs fun i _ hi => ?_
  rw [Finsupp.notMem_support_iff.mp hi, hf]

@[simp] theorem weight_zero : weight 0 = 0 := by simp [weight]
@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass, Columns]

theorem weight_extend (p : Y) {s : Finset ℤ} (hs : p.coeff.support ⊆ s) :
    weight p = ∑ j ∈ s, (p.coeff j).natAbs :=
  extend_sum Int.natAbs rfl _ hs

theorem mass_extend (p : XY) {s : Finset ℤ} (hs : Columns p ⊆ s) :
    mass p = ∑ i ∈ s, weight (p.coeff i) :=
  extend_sum weight weight_zero _ hs

@[simp] theorem weight_single (j b : ℤ) :
    weight (single j b) = b.natAbs := by
  rw [weight_extend _ (s := {j}) (by simpa only [coeff_single] using
     (Finsupp.support_single_subset (a := j) (b := b)))]
  simp

@[simp] theorem mass_single (i : ℤ) (q : Y) :
    mass (single i q) = weight q := by
  rw [mass_extend _ (s := {i}) (by simpa only [Columns, coeff_single] using
     (Finsupp.support_single_subset (a := i) (b := q)))]
  simp

theorem weight_add (p q : Y) : weight (p+q) ≤ weight p + weight q := by
  let s := p.coeff.support ∪ q.coeff.support
  rw [weight_extend (p+q) (s := s) (by rw [coeff_add]; exact Finsupp.support_add),
      weight_extend p (s := s) subset_union_left, weight_extend q (s := s) subset_union_right,
      ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [coeff_add, Finsupp.add_apply]
  exact Int.natAbs_add_le _ _

@[simp] theorem weight_neg (p : Y) : weight (-p) = weight p := by
  simp [weight]

theorem weight_sub (p q : Y) : weight (p-q) ≤ weight p + weight q := by
  simpa only [sub_eq_add_neg, weight_neg] using weight_add p (-q)

theorem mass_add (p q : XY) : mass (p+q) ≤ mass p + mass q := by
  let s := Columns p ∪ Columns q
  rw [mass_extend (p+q) (s := s) (by unfold Columns; rw [coeff_add]; exact Finsupp.support_add),
      mass_extend p (s := s) subset_union_left, mass_extend q (s := s) subset_union_right,
      ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [coeff_add, Finsupp.add_apply]
  exact weight_add _ _

@[simp] theorem mass_neg (p : XY) : mass (-p) = mass p := by
  simp [mass,Columns]

theorem mass_sub (p q : XY) : mass (p-q) ≤ mass p + mass q := by
  simpa only [sub_eq_add_neg, mass_neg] using mass_add p (-q)

theorem mass_sum {α : Type*} (s : Finset α) (p : α → XY) :
    mass (∑ i ∈ s, p i) ≤ ∑ i ∈ s, mass (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (mass_add _ _).trans (Nat.add_le_add_left ih _)

theorem weight_sum {α : Type*} (s : Finset α) (p : α → Y) :
    weight (∑ i ∈ s, p i) ≤ ∑ i ∈ s, weight (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (weight_add _ _).trans (Nat.add_le_add_left ih _)

@[simp] theorem weight_shift (p : Y) (j b : ℤ) :
    weight (p * single j b) = weight p * b.natAbs := by
  have hs : (p * single j b).coeff.support ⊆ p.coeff.support.image (· + j) := by
    exact support_coeff_mul_single_subset p b j
  rw [weight_extend _ hs, sum_image (by intro i _ k _ eq; exact add_right_cancel eq)]
  simp [weight, sum_mul, Int.natAbs_mul]

@[simp] theorem weight_revY (p : Y) : weight (revY p) = weight p := by
  have hs : (revY p).coeff.support ⊆ p.coeff.support.image Neg.neg := by
    intro z hz
    refine mem_image.mpr ⟨-z, ?_, neg_neg z⟩
    simpa [Finsupp.mem_support_iff] using hz
  rw [weight_extend _ hs, sum_image (by intro i _ k _ eq; exact neg_injective eq)]
  simp [weight]

theorem mass_le_energy (p : XY) : (mass p : ℤ) ≤ energy p := by
  simp only [mass, weight, Nat.cast_sum, Int.natCast_natAbs, energy, atXY]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  let z := (p.coeff i).coeff j
  change |z| ≤ z^2
  have a := sq_abs z
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  have b : (1:ℤ) ≤ |z| := Int.add_one_le_iff.mpr (abs_pos.mpr h)
  nlinarith

end Diffraction.General
