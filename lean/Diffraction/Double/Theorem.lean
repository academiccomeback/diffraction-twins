import Diffraction.Double.Law
import Diffraction.Double.Count
import Diffraction.Double.List

set_option autoImplicit false
noncomputable section
namespace Diffraction.Double
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! Uniqueness in the larger 26 by 9 example on p. 24. -/

abbrev Label := Bool × Changes
def labels := (univ : Finset Bool) ×ˢ possible 26 9 2
def reading (l : Label) := residue (editedMask (start l.1) l.2)
def core := labels.erase (true,∅)

theorem possible_eq (w h k : ℕ) : possible w h k =
    (range (k+1)).biUnion fun j => (range w ×ˢ range h).powersetCard j := by
  ext E
  simp only [possible,mem_filter,mem_powerset,mem_biUnion,mem_range,mem_powersetCard]
  constructor
  · exact fun ⟨a,b⟩ => ⟨_,Nat.lt_succ_of_le b,a,rfl⟩
  · rintro ⟨j,hj,a,rfl⟩
    exact ⟨a,Nat.le_of_lt_succ hj⟩

theorem possible_card (w h k : ℕ) : (possible w h k).card =
    ∑ i ∈ range (k+1), (w*h).choose i := by
  rw [possible_eq,card_biUnion]
  · simp [card_powersetCard]
  · intro i _ j _ ne
    exact disjoint_left.mpr fun _ x y =>
      ne ((mem_powersetCard.mp x).2.symm.trans (mem_powersetCard.mp y).2)

set_option maxRecDepth 8192 in
theorem count : labels.card = 54992 := by
  rw [labels,card_product,card_univ,Fintype.card_bool,possible_card]
  decide +kernel

theorem label_iff (l : Label) : l ∈ labels ↔ l.2 ∈ possible 26 9 2 :=
  ⟨fun h => (mem_product.mp h).2, fun h => mem_product.mpr ⟨mem_univ _,h⟩⟩

theorem pristine (b : Bool) : (b,(∅ : Changes)) ∈ labels := by
  rw [label_iff, possible_iff]; simp [inside]

theorem lower : 54991 ≤ (labels.image reading).card := by
  obtain ⟨_,K,size,e⟩ := catalog_sound total
  rw [← size]
  apply card_le_card
  intro k hk
  obtain ⟨_,_,u,rfl⟩ := e k hk
  exact mem_image.mpr ⟨(side u,together u),(label_iff _).mpr (together_ok u),key_ok u⟩

theorem clean : reading (true,∅) = reading (false,∅) := by
  simp only [reading,editedMask,delta,sum_empty,add_zero,start,Bool.false_eq_true,↓reduceIte,
    residue,Family.homometry]

theorem collapse {a : Label} (ha : a ∈ labels) :
    ∃ d ∈ core, reading d = reading a ∧ d.2 = a.2 ∧ (a.2 ≠ ∅ → d = a) := by
  by_cases e : a = (true,∅)
  · subst a
    exact ⟨(false,∅),mem_erase.mpr ⟨by simp,pristine _⟩,clean.symm,rfl,by simp⟩
  exact ⟨a,mem_erase.mpr ⟨e,ha⟩,rfl,rfl,fun _ => rfl⟩

theorem core_inj : Set.InjOn reading ↑core := by
  have h : labels.image reading ⊆ core.image reading := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    obtain ⟨d,hd,e,_⟩ := collapse ha
    exact mem_image.mpr ⟨d,hd,e⟩
  have size : core.card = 54991 := by
    rw [core,card_erase_of_mem (pristine true),count]
  exact card_image_iff.mp (le_antisymm card_image_le
    (size.le.trans (lower.trans (card_le_card h))))

theorem uniqueness {a b : Label} (ha : a ∈ labels) (hb : b ∈ labels)
    (h : reading a = reading b) : a = b ∨ a.2 = ∅ ∧ b.2 = ∅ := by
  obtain ⟨c,hc,ec,ac,sc⟩ := collapse ha
  obtain ⟨d,hd,ed,bd,sd⟩ := collapse hb
  have eq := core_inj hc hd (ec.trans (h.trans ed.symm))
  have e := ac.symm.trans ((congrArg Prod.snd eq).trans bd)
  by_cases u : a.2 = ∅
  · exact .inr ⟨u,e.symm.trans u⟩
  exact .inl ((sc u).symm.trans (eq.trans (sd (by rwa [← e]))))

/-- Both the side and the unordered set of toggled sites can be found
from full powers, with the single exception of two pristine labels. -/
theorem identify (a b : Bool) {P Q : Changes} (hp : P ∈ possible 26 9 2)
    (hq : Q ∈ possible 26 9 2) :
    (∀ u v, intensity (editedMask (start a) P) u v = intensity (editedMask (start b) Q) u v) ↔
      (a = b ∧ P = Q) ∨ (P = ∅ ∧ Q = ∅) := by
  constructor
  · intro h
    rcases uniqueness ((label_iff (a,P)).mpr hp) ((label_iff (b,Q)).mpr hq) (separated h) with e|e
    · exact .inl (Prod.mk.inj e)
    · exact .inr e
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact fun _ _ => rfl
    rw [intensity_eq_iff]
    cases a <;> cases b <;>
      simp only [editedMask,delta,sum_empty,add_zero,start,Bool.false_eq_true,↓reduceIte,
        Family.homometry]


theorem image_count : (labels.image reading).card = 54991 := by
  have sz : core.card = 54991 := by
    rw [core,card_erase_of_mem (pristine true),count]
  have h : labels.image reading ⊆ core.image reading := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    obtain ⟨d,hd,e,_⟩ := collapse ha
    exact mem_image.mpr ⟨d,hd,e⟩
  exact le_antisymm ((card_le_card h).trans (card_image_le.trans sz.le)) lower

/-- The count concerns actual whole-plane intensity functions. -/
def spectrum (c : Label) := intensity (editedMask (start c.1) c.2)
open scoped Classical in
theorem spectra : ((labels.image spectrum).card = 54991) := by
  classical
  have single : Set.InjOn spectrum ↑core := by
    intro a ha b hb h
    apply core_inj ha hb
    exact separated (fun u v => congrFun (congrFun h u) v)
  have h : labels.image spectrum = core.image spectrum := by
    apply Subset.antisymm _ (image_subset_image (erase_subset _ _))
    intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    obtain ⟨d,hd,e,_⟩ := collapse ha
    refine mem_image.mpr ⟨d,hd,?_⟩
    have hd' := (mem_erase.mp hd).2
    have eq := uniqueness hd' ha e
    funext u v
    rcases eq with rfl|eq
    · rfl
    exact (identify d.1 a.1 ((label_iff _).mp hd') ((label_iff _).mp ha)).mpr (.inr eq) u v
  rw [h,card_image_iff.mpr single,core,card_erase_of_mem (pristine true),count]

end Diffraction.Double
