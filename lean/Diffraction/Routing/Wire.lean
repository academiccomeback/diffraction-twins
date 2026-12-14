import Diffraction.Routing.Channels

/-! A threshold argument for the deletion bound. Starting with a fine
cut, assign to a coarse site the smallest number of reachable sites on any
of its arm patches. All thresholds that this tile blocks are charged to
distinct deletions within the tile. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Routing
open Finset Function
namespace Cut
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {m j : ℕ} {x : ι}
  {A E : Mask ι} {w p q : Point ι} {a : Port ι}

private def holes (m : ℕ) (E : Mask ι) (p : Point ι) : Mask ι :=
  (tile ι m).filter (fun u => place m p u ∈ E)

private def out (m : ℕ) (x : ι) (A E : Mask ι) (p : Point ι) (b : Port ι) : Mask ι := by
  classical
  exact (patch m b).filter (fun v => Reach x Face (liftMask m A \ E) (place m p v))

private theorem mem_out {v : Point ι} :
    v ∈ out m x A E p a ↔ v ∈ patch m a ∧ Reach x Face (liftMask m A \ E) (place m p v) := by
  classical
  simp only [out,mem_filter]

private def level (m : ℕ) (x : ι) (A E : Mask ι) (p : Point ι) : ℕ :=
  (univ : Finset (Port ι)).inf' ⟨(x,true),mem_univ _⟩ (fun b => (out m x A E p b).card)

private theorem lt_out (h : j < level m x A E p) (b : Port ι) :
    j < (out m x A E p b).card :=
  (lt_inf'_iff _).mp h b (mem_univ _)

/-- Each incoming route either arrives at the chosen exit patch or has
a deleted site. Its entry coordinate is recovered by the same label map. -/
private theorem transfer (hm : 0 < m) (hp : p ∈ A) {U : Mask ι} (hU : U ⊆ patch m a)
    (entry : ∀ u ∈ U, place m p u ∉ E → Reach x Face (liftMask m A \ E) (place m p u))
    (b : Port ι) : U.card ≤ (out m x A E p b).card + (holes m E p).card := by
  have sub : U ⊆ (out m x A E p b).image (label m a b) ∪
      (holes m E p).image (label m a b) := by
    intro u hu
    rw [mem_union]
    by_cases dead : u ∈ (holes m E p).image (label m a b)
    · exact .inr dead
    left
    obtain ⟨v,hv,path⟩ := route hm a b (hU hu)
    have safe (w : Point ι) (hw : w ∈ tile ι m ∧ label m a b w = u) :
        place m p w ∉ E := by
      intro he
      exact dead (mem_image.mpr ⟨w,mem_filter.mpr ⟨hw.1,he⟩,hw.2⟩)
    have follow : Reach x Face (liftMask m A \ E) (place m p v) ∧ label m a b v = u := by
      clear hv
      induction path with
      | start hw => exact ⟨entry _ hu (safe _ hw),hw.2⟩
      | step _ hw adj ih =>
        exact ⟨.next ih.1 (mem_sdiff.mpr
          ⟨mem_lift.mpr ⟨p,hp,_,hw.1,rfl⟩,safe _ hw⟩) (place_face m p adj),hw.2⟩
    exact mem_image.mpr ⟨v,mem_out.mpr ⟨hv,follow.1⟩,follow.2⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

private def blocked (m : ℕ) (x : ι) (A E : Mask ι) (j : ℕ) : Mask ι :=
  A.filter fun p => level m x A E p ≤ j ∧ j < level m x A E p + (holes m E p).card

private theorem raise_level (hm : 0 < m) (hp : p ∈ A \ blocked m x A E j)
    {U : Mask ι} (hU : U ⊆ patch m a) (many : j < U.card)
    (entry : ∀ u ∈ U, place m p u ∉ E → Reach x Face (liftMask m A \ E) (place m p u)) :
    j < level m x A E p := by
  obtain ⟨alive,notCut⟩ := mem_sdiff.mp hp
  have le : U.card - (holes m E p).card ≤ level m x A E p := by
    apply le_inf'
    exact fun b _ => Nat.sub_le_iff_le_add.mpr (transfer hm alive hU entry b)
  by_contra! h
  exact notCut (mem_filter.mpr ⟨alive,h,by omega⟩)

private def across (m : ℕ) (a : Port ι) (u : Point ι) :=
  update u a.1 (edge m (!a.2))

private theorem across_patch {u : Point ι} (hu : u ∈ patch m a) :
    across m a u ∈ patch m (a.1,!a.2) := by
  refine mem_patch.mpr ⟨update_self _ _ _,?_⟩
  intro i hi
  rw [across,update_of_ne hi]
  exact (mem_patch.mp hu).2 i hi

private theorem across_inj : Set.InjOn (across m a) ↑(patch m a) := by
  intro u hu v hv eq
  funext i
  by_cases e : i = a.1
  · rw [e,(mem_patch.mp hu).1,(mem_patch.mp hv).1]
  · simpa only [across,update_of_ne e] using congrFun eq i

private theorem seam (m : ℕ) (adj : Face p q) :
    ∃ a : Port ι, ∀ u ∈ patch m a, Face (place m p u) (place m q (across m a u)) := by
  obtain ⟨i,h,other⟩ := adj
  rcases h with h | h
  · refine ⟨(i,true),?_⟩
    intro u hu
    have h' : u i = 3*(m:ℤ)-1 := (mem_patch.mp hu).1
    refine ⟨i,.inl ?_,?_⟩
    · simp [across,place,edge,h,h']
      ring
    · exact fun j hj => by simp [across,place,hj,other j hj]
  · refine ⟨(i,false),?_⟩
    intro u hu
    have h' : u i = 0 := (mem_patch.mp hu).1
    refine ⟨i,.inr ?_,?_⟩
    · simp [across,place,edge,h,h']
      ring
    · exact fun j hj => by simp [across,place,hj,other j hj]

private theorem reachable (hm : 0 < m) (hj : j < m^(Fintype.card ι-1))
    (h : Reach x Face (A \ blocked m x A E j) p) : j < level m x A E p := by
  induction h with
  | @start p hp left =>
    apply raise_level hm hp (Subset.refl (patch m (x,false))) (by rwa [card_patch])
    intro u hu safe
    have e : u x = 0 := (mem_patch.mp hu).1
    exact .start (mem_sdiff.mpr ⟨mem_lift.mpr ⟨p,(mem_sdiff.mp hp).1,u,patch_tile hm hu,rfl⟩,
      safe⟩) (by simp [place,left,e])
  | @next p q _ hq adj ih =>
    obtain ⟨a,join⟩ := seam m adj
    have sub : out m x A E p a ⊆ patch m a := fun _ hu => (mem_out.mp hu).1
    have entry : (out m x A E p a).image (across m a) ⊆ patch m (a.1,!a.2) := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact across_patch (sub hu)
    apply raise_level hm hq entry
    · rw [card_image_of_injOn (across_inj.mono sub)]
      exact lt_out ih a
    · intro v hv safe
      have ev := patch_tile hm (entry hv)
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact .next (mem_out.mp hu).2 (mem_sdiff.mpr
        ⟨mem_lift.mpr ⟨q,(mem_sdiff.mp hq).1,_,ev,rfl⟩,safe⟩) (join u (sub hu))

private theorem coarse_cut (hm : 0 < m) (hj : j < m^(Fintype.card ι-1))
    (cut : ¬ Cross x Face (spread m w) (liftMask m A \ E)) :
    wire x w A ≤ (blocked m x A E j).card := by
  apply wire_le (filter_subset _ _)
  rintro ⟨p,h,exit⟩
  have many := lt_out (reachable hm hj h) (x,true)
  obtain ⟨u,hu⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) many)
  obtain ⟨patch,follow⟩ := mem_out.mp hu
  have he : u x = 3*(m:ℤ)-1 := (mem_patch.mp patch).1
  apply cut
  refine ⟨_,follow,?_⟩
  unfold place spread
  rw [he,← exit]
  ring

/-- Tally deletions tile by tile. Translated tiles are disjoint. -/
private theorem count_holes (hm : 0 < m) (A E : Mask ι) :
    (∑ p ∈ A, (holes m E p).card) ≤ E.card := by
  let D := fun p => (holes m E p).image (place m p)
  have sizes (p) : (D p).card = (holes m E p).card := by
    apply card_image_of_injective
    exact fun u v e => funext fun i => add_left_cancel (congrFun e i)
  have disj : (↑A : Set (Point ι)).PairwiseDisjoint D := by
    intro p _ q _ ne
    apply disjoint_left.mpr
    intro t h₁ h₂
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h₁
    obtain ⟨v,hv,e⟩ := mem_image.mp h₂
    exact ne (place_unique hm (mem_filter.mp hu).1 (mem_filter.mp hv).1 e.symm).1
  have sub : A.biUnion D ⊆ E := by
    intro t ht
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hu).2
  have h := card_le_card sub
  rw [card_biUnion disj] at h
  simpa only [sizes] using h

private theorem count_blocks (hm : 0 < m) (x : ι) (A E : Mask ι) (N : ℕ) :
    (∑ j ∈ range N, (blocked m x A E j).card) ≤ E.card := by
  simp only [blocked,card_filter]
  rw [sum_comm]
  apply le_trans _ (count_holes hm A E)
  apply sum_le_sum
  intro p _
  rw [← card_filter]
  apply le_trans (card_le_card (show _ ⊆ Ico (level m x A E p)
    (level m x A E p + (holes m E p).card) from
    fun _ hj => mem_Ico.mpr (mem_filter.mp hj).2))
  rw [Nat.card_Ico]
  omega

/-- Every fine cut pays for a full family of coarse cuts. -/
theorem wire_cut_bound (hm : 0 < m)
    (cut : ¬ Cross x Face (spread m w) (liftMask m A \ E)) :
    m^(Fintype.card ι-1) * wire x w A ≤ E.card := by
  let N := m^(Fintype.card ι-1)
  calc
    _ = ∑ _j ∈ range N, wire x w A := by simp [N]
    _ ≤ ∑ j ∈ range N, (blocked m x A E j).card :=
      sum_le_sum (fun _ hj => coarse_cut hm (mem_range.mp hj) cut)
    _ ≤ E.card := count_blocks hm x A E N

end Cut

/-- The deletion inequality of Theorem 7 holds in every finite dimension. -/
theorem wire_lift {ι : Type*} [DecidableEq ι] [Fintype ι] {m : ℕ}
    (hm : 0 < m) (x : ι) (w : Point ι) (A : Mask ι) :
    m^(Fintype.card ι-1) * wire x w A ≤ wire x (spread m w) (liftMask m A) := by
  obtain ⟨E,_,size,cut⟩ := wire_spec x (spread m w) (liftMask m A)
  rw [← size]
  exact Cut.wire_cut_bound hm cut

end Diffraction.Routing

