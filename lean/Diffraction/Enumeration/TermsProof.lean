import Diffraction.Enumeration.Coordinates

/-! Each term list indexes the full antidiagonal after removing the
coefficients that vanish by the factor degree bounds. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Matrix
open Manifest MvPolynomial Finset

variable {p s t : Shape} {u v : Index Axis} {i j : ℕ} {U V : Poly Axis Bit}

theorem terms_nodup (s t p : Shape) : (terms s t p).Nodup := by
  apply List.Nodup.filterMap _ List.nodup_range
  intro a b c h g
  change matchTerm s t p a = some c at h
  change matchTerm s t p b = some c at g
  simp only [matchTerm] at h g
  split at h <;> split at g <;> simp_all
  exact (Prod.mk.inj (h.trans g.symm)).1

theorem terms_iff : (i,j) ∈ terms s t p ↔
    i < s.volume ∧ j < t.volume ∧ stamp s i + stamp t j = tag p := by
  simp only [terms,List.mem_filterMap,List.mem_range,matchTerm]
  constructor
  · rintro ⟨a,ha,e⟩
    split at e
    · next h =>
      rw [Bool.and_eq_true] at h
      obtain ⟨h₁,h₂⟩ := h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      refine ⟨ha,place_lt h₂,?_⟩
      rw [stamp_place h₂,tag_sub]
      exact add_tsub_cancel_of_le (lower_iff.mp h₁)
    · contradiction
  · rintro ⟨hi,hj,eq⟩
    refine ⟨i,hi,?_⟩
    have low : lower (locate s i) p = true := by
      rw [lower_iff,← eq]
      exact le_self_add
    have dif : sub p (locate s i) = locate t j := by
      apply (Function.LeftInverse.injective (show Function.LeftInverse coords tag from coords_tag))
      rw [tag_sub,← eq]
      exact add_tsub_cancel_left _ _
    rw [low,dif,locate_fits hj,place_locate]
    rfl

theorem terms_sum (hu : Fits u U) (hv : Fits v V) (p : Shape) :
    ((terms (lengths u) (lengths v) p).map (fun t =>
      coeff (stamp (lengths u) t.1) U * coeff (stamp (lengths v) t.2) V)).sum =
    coeff (tag p) (U*V) := by
  classical
  let D := (antidiagonal (tag p)).filter (fun t => t.1 ≤ u ∧ t.2 ≤ v)
  rw [coeff_mul,← List.sum_toFinset _ (terms_nodup ..)]
  trans ∑ t ∈ D, coeff t.1 U * coeff t.2 V
  · apply sum_bij (fun t _ => (stamp (lengths u) t.1,stamp (lengths v) t.2))
    · rintro ⟨i,j⟩ ht
      obtain ⟨hi,hj,e⟩ := terms_iff.mp (List.mem_toFinset.mp ht)
      exact mem_filter.mpr ⟨mem_antidiagonal.mpr e,stamp_bound hi,stamp_bound hj⟩
    · intro _ _ _ _ e
      exact Prod.ext (stamp_inj (Prod.mk.inj e).1) (stamp_inj (Prod.mk.inj e).2)
    · rintro ⟨a,b⟩ ht
      obtain ⟨g,ha,hb⟩ := mem_filter.mp ht
      have fa : fits (coords a) (lengths u) = true := fits_lengths.mpr (by rwa [tag_coords])
      have fb : fits (coords b) (lengths v) = true := fits_lengths.mpr (by rwa [tag_coords])
      refine ⟨(place (lengths u) (coords a),place (lengths v) (coords b)),?_,?_⟩
      · apply List.mem_toFinset.mpr
        apply terms_iff.mpr
        refine ⟨place_lt fa,place_lt fb,?_⟩
        rw [stamp_place fa,stamp_place fb,tag_coords,tag_coords]
        exact mem_antidiagonal.mp g
      · simp only [stamp_place fa,stamp_place fb,tag_coords]
    · intros; rfl
  · apply sum_subset (filter_subset _ _)
    intro t ht outside
    rw [mem_filter, and_iff_right ht] at outside
    by_cases h : t.1 ≤ u
    · rw [hv.zero (fun e => outside ⟨h,e⟩),mul_zero]
    · rw [hu.zero h,zero_mul]

end Diffraction.Enumeration.Matrix
