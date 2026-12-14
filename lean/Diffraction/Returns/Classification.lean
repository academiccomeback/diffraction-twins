import Diffraction.Returns.Twins

set_option autoImplicit false
noncomputable section
namespace Diffraction.Returns
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! After removing thirteen explicitly paired B
labels, we still realize every key. Exactly 685069 candidates remain,
and the independently checked certificate gives at least that many
different keys. Thus every possible further equality is excluded. -/

variable {c d : Candidate} {E G : Pattern}

theorem first_mem (h : (false,E) ∈ labels 4) : (false,E) ∈ uniqueSet := by
  exact mem_sdiff.mpr ⟨h,by simp [removed]⟩

theorem restored (h : c ∈ labels 4) :
    ∃ d ∈ uniqueSet, reading d = reading c ∧ d.2.card = c.2.card ∧
      (d = c ∨ ∃ j < 13, c = (true,second j) ∧ d = (false,first j)) := by
  by_cases rm : c ∈ removed
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp rm
    have e := mem_range.mp hj
    obtain ⟨a,_,b⟩ := twin_valid e
    exact ⟨_,first_mem a,twin_key e,b,.inr ⟨j,e,rfl,rfl⟩⟩
  exact ⟨_,mem_sdiff.mpr ⟨h,rm⟩,rfl,rfl,.inl rfl⟩

theorem image_subset : (labels 4).image reading ⊆ uniqueSet.image reading := by
  intro x hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
  obtain ⟨d,hd,he,_⟩ := restored hc
  exact mem_image.mpr ⟨d,hd,he⟩

theorem unique_inj : Set.InjOn reading ↑uniqueSet := by
  apply card_image_iff.mp
  refine le_antisymm card_image_le ?_
  exact unique_card.le.trans (certified_card.trans (card_le_card image_subset))

theorem images_four : ((labels 4).image reading).card = 685069 :=
  le_antisymm ((card_le_card image_subset).trans (card_image_le.trans unique_card.le)) certified_card

theorem classification (ha : (false,E) ∈ labels 4) (hb : (true,G) ∈ labels 4) :
    sameLight (false,E) (true,G) ↔ ∃ j < 13, E = first j ∧ G = second j := by
  constructor
  · intro h
    obtain ⟨d,hd,he,_,caseD⟩ := restored hb
    have e : (false,E) = d :=
      unique_inj (first_mem ha) hd ((reading_eq ha hb h).trans he.symm)
    rcases caseD with rfl|⟨j,hj,g,rfl⟩
    · simp at e
    exact ⟨j,hj,congrArg Prod.snd e,congrArg Prod.snd g⟩
  · rintro ⟨j,hj,rfl,rfl⟩
    exact twin_light hj

theorem le_four (h : c ∈ labels 3) : c ∈ labels 4 :=
  label_iff.mpr ⟨(label_iff.mp h).1,(label_iff.mp h).2.trans (by decide)⟩

theorem restore_three (h : c ∈ labels 3) :
    ∃ d ∈ uniqueSet, reading d = reading c ∧ d.2 = c.2 ∧ (c.2 ≠ ∅ → d = c) := by
  obtain ⟨d,hd,he,_,caseD⟩ := restored (le_four h)
  rcases caseD with rfl|⟨j,hj,rfl,rfl⟩
  · exact ⟨_,hd,he,rfl,fun _ => rfl⟩
  have e : j = 12 := by
    have n := (label_iff.mp h).2
    by_contra z
    simp [second,z,four_size] at n
  exact ⟨_,hd,he,by simp [first,second,e],by simp [second,e]⟩

/-- First assertion of Result 10. The only collision through radius three
is the clean pair, even when edit counts and side are unknown. -/
theorem identify_three (ha : c ∈ labels 3) (hb : d ∈ labels 3) (h : sameLight c d) :
    c = d ∨ c.2 = ∅ ∧ d.2 = ∅ := by
  obtain ⟨a,ma,ea,ca,sa⟩ := restore_three ha
  obtain ⟨b,mb,eb,cb,sb⟩ := restore_three hb
  have eq := unique_inj ma mb (ea.trans ((reading_eq ha hb h).trans eb.symm))
  have e := ca.symm.trans ((congrArg Prod.snd eq).trans cb)
  by_cases u : c.2 = ∅
  · exact .inr ⟨u,e.symm.trans u⟩
  exact .inl ((sa u).symm.trans (eq.trans (sb (by rwa [← e]))))

end Diffraction.Returns
