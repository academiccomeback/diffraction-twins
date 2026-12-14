import Diffraction.Returns.CertifiedCount
import Diffraction.Returns.Projection

set_option autoImplicit false
noncomputable section
namespace Diffraction.Returns
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! The entire candidate class and a lower bound for the cardinality of
its image. There is no list-of-edits assumption on the candidate. -/

abbrev Candidate := Bool × Pattern
def alternatives (r : ℕ) :=
  (range (r+1)).biUnion (fun j => (range 54).powersetCard j)
def labels (r : ℕ) := (univ : Finset Bool) ×ˢ alternatives r
def imageOf (c : Candidate) := paint c.1 c.2
def reading (c : Candidate) := key (imageOf c)
def object (c : Candidate) := sheet (imageOf c)
def sameLight (c d : Candidate) := ∀ u v, intensity (object c) u v = intensity (object d) u v

variable {c d : Candidate} {r : ℕ}

theorem label_iff : c ∈ labels r ↔ Legal c.2 ∧ c.2.card ≤ r := by
  simp only [labels,mem_product,mem_univ,true_and,alternatives,mem_biUnion,mem_range,
    mem_powersetCard]
  constructor
  · rintro ⟨j,hj,inc,e⟩
    exact ⟨fun i hi => mem_range.mp (inc hi),by omega⟩
  · rintro ⟨h,e⟩
    exact ⟨_,Nat.lt_succ_of_le e,fun i hi => mem_range.mpr (h _ hi),rfl⟩

theorem legal_image (h : c ∈ labels r) : Legal (imageOf c) :=
  (initial_legal c.1).change_ok (label_iff.mp h).1

theorem labels_card (r : ℕ) :
    (labels r).card = 2 * ∑ i ∈ range (r+1), Nat.choose 54 i := by
  rw [labels,card_product,card_univ,Fintype.card_bool,alternatives,card_biUnion]
  · simp [card_powersetCard]
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ x y =>
      ne ((mem_powersetCard.mp x).2.symm.trans (mem_powersetCard.mp y).2)

set_option maxRecDepth 8192 in
theorem size_three : (labels 3).card = 52580 := by
  rw [labels_card]
  decide +kernel

set_option maxRecDepth 8192 in
theorem size_four : (labels 4).card = 685082 := by
  rw [labels_card]
  decide +kernel

theorem reading_eq (hc : c ∈ labels r) (hd : d ∈ labels r) (h : sameLight c d) :
    reading c = reading d := key_of_intensity (legal_image hc) (legal_image hd) h

theorem certified_card : 685069 ≤ ((labels 4).image reading).card := by
  obtain ⟨_,K,size,insideK⟩ := catalog_sound certifiedCount
  rw [← size]
  apply card_le_card
  intro k hk
  obtain ⟨_,_,u,rfl⟩ := insideK k hk
  let c : Candidate := (side u, edits u)
  have h : c ∈ labels 4 := label_iff.mpr ⟨edits_legal u,edits_small u⟩
  refine mem_image.mpr ⟨c,h,?_⟩
  rw [reading,← fingerprint_ink (legal_image h),compiled,compiled_ink]
  rfl

end Diffraction.Returns
