import Diffraction.Returns.Result10

set_option autoImplicit false
noncomputable section
namespace Diffraction.Returns
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! Count spectra as functions, rather than residues. -/
open scoped Classical

def spectrum (c : Candidate) := intensity (object c)

theorem clean_mem (b : Bool) : (b,(∅ : Pattern)) ∈ labels 3 :=
  label_iff.mpr ⟨by simp [Legal],by simp⟩

theorem clean_eq : spectrum (false,∅) = spectrum (true,∅) := by
  funext u v
  simpa only [spectrum,first,second,↓reduceIte] using twin_light (j:=12) (by decide) u v

private theorem remove_clean {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (h : a ∈ s) (n : s.card = 52580) : (s.erase a).card = 52579 := by
  rw [card_erase_of_mem h,n]

theorem spectra_three : ((labels 3).image spectrum).card = 52579 := by
  let l := (labels 3).erase (true,∅)
  have single : Set.InjOn spectrum ↑l := by
    intro a ha b hb e
    obtain ⟨na,ma⟩ := mem_erase.mp ha
    obtain ⟨nb,mb⟩ := mem_erase.mp hb
    rcases identify_three ma mb (fun u v => congrFun (congrFun e u) v) with eq|⟨ea,eb⟩
    · exact eq
    have t (x : Candidate) (h : x.2 = ∅) (ne : x ≠ (true,∅)) : x = (false,∅) := by
      obtain ⟨i,p⟩ := x
      change p = ∅ at h
      subst p
      cases i
      · rfl
      · exact (ne rfl).elim
    exact (t a ea na).trans (t b eb nb).symm
  have h : (labels 3).image spectrum = l.image spectrum := by
    apply Subset.antisymm _ (image_subset_image (erase_subset _ _))
    intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    by_cases e : a = (true,∅)
    · subst a
      exact mem_image.mpr ⟨(false,∅),mem_erase.mpr ⟨by simp,clean_mem false⟩,clean_eq⟩
    exact mem_image.mpr ⟨a,mem_erase.mpr ⟨e,ha⟩,rfl⟩
  rw [h,card_image_iff.mpr single]
  exact remove_clean (clean_mem true) size_three

theorem spectra_four : ((labels 4).image spectrum).card = 685069 := by
  have single : Set.InjOn spectrum ↑uniqueSet := by
    intro a ha b hb e
    exact unique_inj ha hb (reading_eq (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1
      (fun u v => congrFun (congrFun e u) v))
  have h : (labels 4).image spectrum = uniqueSet.image spectrum := by
    apply Subset.antisymm _ (image_subset_image sdiff_subset)
    intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    obtain ⟨d,hd,_,_,m⟩ := restored ha
    refine mem_image.mpr ⟨d,hd,?_⟩
    rcases m with rfl|⟨j,hj,rfl,rfl⟩
    · rfl
    funext u v
    exact twin_light hj u v
  rw [h,card_image_iff.mpr single,unique_card]

end Diffraction.Returns
