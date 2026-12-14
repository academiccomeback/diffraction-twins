import Diffraction.Margin.Energy

set_option autoImplicit false
noncomputable section
namespace Diffraction.Margin
open Returns General AddMonoidAlgebra Finset
open scoped Pointwise


/-! Why a short comparison list suffices. When the populations agree, a
squared distance below 2d implies that fewer than d of the first 93
histogram entries differ. At least one residue class is then untouched.
For a one-edit table we simply use the zero projection. -/

variable {S T : Pattern} {r m d k : ℕ} {a b : Candidate}

theorem misses (h : halfSq S T < (d:ℤ)) :
    ∃ i < d, ∀ j < 93, j%d=i → hist S j = hist T j := by
  let W := (range 93).filter (fun j => hist S j ≠ hist T j)
  have count : (W.card:ℤ) ≤ halfSq S T := by
    have c : (W.card:ℤ) = ∑ _j ∈ W, (1:ℤ) := by simp
    rw [c]
    refine le_trans (sum_le_sum (s:=W)
      (g:=fun j => ((hist S j:ℤ)-hist T j)^2) ?_) ?_
    · intro j hj
      have e := (mem_filter.mp hj).2
      rcases lt_or_gt_of_ne e with z|z
      · nlinarith [show (hist S j:ℤ)+1 ≤ hist T j by omega]
      nlinarith [show (hist T j:ℤ)+1 ≤ hist S j by omega]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have notall : ¬range d ⊆ W.image (fun j => j%d) := by
    intro incl
    have c := (card_le_card incl).trans card_image_le
    rw [card_range] at c
    omega
  obtain ⟨i,hi,absent⟩ := not_subset.mp notall
  refine ⟨i,mem_range.mp hi,fun j hj e => ?_⟩
  by_contra bad
  exact absent (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,bad⟩,e⟩)

set_option maxRecDepth 8192 in
theorem initial_size (b : Bool) : (initial b).card = 27 := by cases b <;> decide +kernel

theorem surviving (hr : r ≤ 3) (ha : a ∈ labels r) : 24 ≤ (imageOf a).card := by
  have incl : initial a.1 ⊆ imageOf a ∪ a.2 := by
    intro i hi
    by_cases e : i ∈ a.2
    · exact mem_union.mpr (.inr e)
    exact mem_union.mpr (.inl ((change_mem i).mpr (.inl ⟨hi,e⟩)))
  have c := (card_le_card incl).trans (card_union_le _ _)
  rw [initial_size] at c
  have := (label_iff.mp ha).2
  omega

theorem population_gap (hs : Legal S) (ht : Legal T) (a : 24 ≤ S.card)
    (b : 24 ≤ T.card) (e : S.card ≠ T.card) : 49 ≤ distSq S T := by
  have gap {x y : ℕ} (h : 24 ≤ y) (p : y < x) : (49:ℤ) ≤ (x:ℤ)^2 - (y:ℤ)^2 := by
    have u : (y:ℤ)+1 ≤ x := by omega
    nlinarith [show (24:ℤ) ≤ y by omega]
  rcases lt_or_gt_of_ne e with g|g
  · rw [distance_symmetric]
    exact (gap a g).trans (asymmetric_bound ht hs)
  exact (gap b g).trans (asymmetric_bound hs ht)

def Scheme (r m d k : ℕ) : Prop :=
  ∀ i < max 1 k, Apart d (view k i) (data r m)

theorem scheme_bound (hr : r ≤ 3) (hd : d ≤ 14) (hk : k=0 ∨ k=d)
    (scheme : Scheme r m d k) (ha : a ∈ subsetCodes r m) (hb : b ∈ subsetCodes r m)
    (ne : number a ≠ number b) :
    2*(d:ℤ) ≤ distSq (imageOf a) (imageOf b) := by
  have h := (mem_filter.mp ha).1
  have g := (mem_filter.mp hb).1
  have s := legal_image h
  have t := legal_image g
  by_contra! small
  have eq : (imageOf a).card = (imageOf b).card := by
    by_contra z
    have := population_gap s t (surviving hr h) (surviving hr g) z
    omega
  rw [split_dist s t,eq,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at small
  have low : halfSq (imageOf a) (imageOf b) < d := by omega
  obtain ⟨i,hi,fullGroup⟩ : ∃ i < max 1 k,
      number a &&& view k i = number b &&& view k i := by
    rcases hk with e|e
    · exact ⟨0,by omega,by simp [e,view]⟩
    · subst k
      obtain ⟨j,hj,clear⟩ := misses low
      exact ⟨j,by omega,same_view s t (by rw [population s,population t,eq]) clear⟩
  have bound := scheme i hi _ (mem_image_of_mem number ha) _ (mem_image_of_mem number hb)
    ne fullGroup
  exact low.not_ge ((Int.ofNat_le.mpr bound).trans (score_le s t))

end Diffraction.Margin
