import Diffraction.General.Words
import Mathlib.Algebra.Field.ZMod

/-! Specialization of sparse linear relations. The elimination step works directly
over the coefficient domain. Its rows can be indexed by all integer exponents. -/

set_option autoImplicit false
noncomputable section
namespace Diffraction.General.Horizontal
open Finset

/-- A dependent finite family remains dependent after mapping all its entries
to another domain. Pivot only at an entry nonzero after specialization. -/
theorem specialize_relation {R K ι J : Type*} [CommRing R] [IsDomain R]
    [CommRing K] [IsDomain K] (φ : R →+* K) (s : Finset ι) (A : ι → J → R)
    (u : ι → R) (hu : ∃ i ∈ s, u i ≠ 0)
    (zero : ∀ j, ∑ i ∈ s, u i * A i j = 0) :
    ∃ v : ι → K, (∃ i ∈ s, v i ≠ 0) ∧ ∀ j, ∑ i ∈ s, v i * φ (A i j) = 0 := by
  classical
  induction s using Finset.induction_on generalizing A u with
  | empty => simp at hu
  | @insert a s ha ih =>
    simp only [sum_insert ha] at zero
    have hne (i) (hi : i ∈ s) : i ≠ a := by rintro rfl; exact ha hi
    by_cases pivot : ∃ p, φ (A a p) ≠ 0
    · obtain ⟨p, hp⟩ := pivot
      have hu' : ∃ i ∈ s, u i ≠ 0 := by
        by_contra! h
        have h0 := zero p
        rw [sum_eq_zero (fun i hi => by rw [h i hi, zero_mul]), add_zero] at h0
        obtain ⟨i, hi, hni⟩ := hu
        rcases mem_insert.mp hi with rfl | hmem
        · exact hni ((mul_eq_zero.mp h0).resolve_right (ne_zero_of_map hp))
        · exact hni (h i hmem)
      let B := fun i j => A a p * A i j - A a j * A i p
      have hB : ∀ j, ∑ i ∈ s, u i * B i j = 0 := by
        intro j
        calc
          _ = A a p * (∑ i ∈ s, u i * A i j) - A a j * (∑ i ∈ s, u i * A i p) := by
            rw [mul_sum, mul_sum, ← sum_sub_distrib]
            exact sum_congr rfl (fun i _ => by dsimp only [B]; ring)
          _ = 0 := by
            rw [eq_neg_of_add_eq_zero_right (zero j), eq_neg_of_add_eq_zero_right (zero p)]
            ring
      obtain ⟨v, ⟨i, hi, hv⟩, hsum⟩ := ih B u hu' hB
      let w := Function.update (fun k => v k * φ (A a p)) a (-(∑ k ∈ s, v k * φ (A k p)))
      refine ⟨w, ⟨i, mem_insert_of_mem hi, ?_⟩, ?_⟩
      · rw [show w i = _ from Function.update_of_ne (hne i hi) _ _]
        exact mul_ne_zero hv hp
      · intro j
        rw [sum_insert ha, show w a = _ from Function.update_self _ _ _]
        refine Eq.trans ?_ (hsum j)
        rw [neg_mul, add_comm, ← sub_eq_add_neg, sum_mul]
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro k hk
        rw [show w k = _ from Function.update_of_ne (hne k hk) _ _]
        simp only [B, map_sub, map_mul]
        ring
    · push Not at pivot
      refine ⟨fun i => if i = a then 1 else 0, ⟨a, mem_insert_self _ _, by simp⟩, ?_⟩
      intro j
      rw [sum_insert ha, sum_eq_zero (fun i hi => by simp [hne i hi])]
      simp [pivot j]

abbrev X₂ := AddMonoidAlgebra (ZMod 2) ℤ

/-- Evaluate y at 1, with coefficients in the two-element field. -/
def residue : Y →+* ZMod 2 :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom _) 1 (fun _ _ => Commute.all _ _)

def reduce : XY →+* X₂ := AddMonoidAlgebra.mapRingHom ℤ residue

theorem residue_monomial (i : ℤ) : residue (AddMonoidAlgebra.single i 1) = 1 := by
  simp [residue, AddMonoidAlgebra.liftNCRingHom_single]

private theorem bit_one {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  have h₁ := x.val_lt
  have h₂ := mt x.val_eq_zero.mp h
  exact (ZMod.natCast_zmod_val x).symm.trans (by rw [show x.val = 1 by omega, Nat.cast_one])

/-- After specialization the coefficients are bits, so a nonempty subset
of the original columns sums to zero. -/
theorem specialize_columns {ι : Type*} (s : Finset ι) (A : ι → XY)
    (u : ι → Y) (hu : ∃ i ∈ s, u i ≠ 0)
    (zero : ∑ i ∈ s, u i • A i = 0) :
    ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, reduce (A i) = 0 := by
  have hz (j : ℤ) : ∑ i ∈ s, u i * (A i).coeff j = 0 := by
    have h := congrArg (fun x : XY => x.coeff j) zero
    simpa only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using h
  obtain ⟨v, ⟨i,hi,hv⟩, hsum⟩ :=
    specialize_relation residue s (fun i j => (A i).coeff j) u hu hz
  refine ⟨s.filter (fun k => v k ≠ 0), filter_subset _ _, ⟨i, mem_filter.mpr ⟨hi,hv⟩⟩, ?_⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, sum_filter]
  refine Eq.trans ?_ (hsum j)
  apply sum_congr rfl
  intro k _
  by_cases hk : v k ≠ 0
  · rw [if_pos hk, bit_one hk, one_mul]
    exact AddMonoidAlgebra.coeff_mapRingHom _ _ _
  · simp [not_not.mp hk]

end Diffraction.General.Horizontal
