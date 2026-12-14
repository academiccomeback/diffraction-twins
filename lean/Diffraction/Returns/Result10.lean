import Diffraction.Returns.Classification
import Diffraction.Returns.Crossings

set_option autoImplicit false
noncomputable section
namespace Diffraction.Returns
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! # Result 10. Exact classification through four edits
Site i has coordinates (i % 6, i / 6). The label universe contains
every subset of the box through the chosen edit budget. -/

def twins := (range 12).image (fun j => (first j, second j))
def working : Finset (Pattern × Pattern) :=
  {(first 4,second 4),(first 10,second 10)}

def ReturnPair (E G : Pattern) : Prop :=
  (false,E) ∈ labels 4 ∧ (true,G) ∈ labels 4 ∧ (E ≠ ∅ ∨ G ≠ ∅) ∧
    sameLight (false,E) (true,G)

variable {E G : Pattern}

theorem returned : ReturnPair E G ↔ (E,G) ∈ twins := by
  constructor
  · rintro ⟨a,b,nonempty,h⟩
    obtain ⟨j,hj,rfl,rfl⟩ := (classification a b).mp h
    have ne : j ≠ 12 := by intro he; simp [first,second,he] at nonempty
    exact mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
  · intro h
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have b := mem_range.mp hj
    have z : j < 13 := by omega
    obtain ⟨a,d,_⟩ := twin_valid z
    refine ⟨a,d,.inr ?_,twin_light z⟩
    intro bad
    have := congrArg Finset.card bad
    simp [second,show j ≠ 12 by omega,four_size] at this

theorem sizes (h : (E,G) ∈ twins) : E.card = 4 ∧ G.card = 4 := by
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have := mem_range.mp hj
  simp [first,second,show j ≠ 12 by omega,four_size]

theorem keeps_iff : ReturnPair E G ∧ Keeps E G ↔ (E,G) ∈ working := by
  rw [returned]
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨j,hj,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rcases (functional (mem_range.mp hj)).mp m with rfl|rfl <;> simp [working]
  · intro h
    rcases mem_insert.mp h with eq|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨mem_image.mpr ⟨4,by decide,rfl⟩,(functional (by decide)).mpr (.inl rfl)⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton.mp m)
    exact ⟨mem_image.mpr ⟨10,by decide,rfl⟩,(functional (by decide)).mpr (.inr rfl)⟩

theorem twins_card : twins.card = 12 := by
  rw [twins,card_image_of_injective,card_range]
  exact fun _ _ h => second_inj (congrArg Prod.snd h)

theorem working_card : working.card = 2 := by
  have h : (first 4,second 4) ≠ (first 10,second 10) :=
    fun eq => (by decide : (4:ℕ) ≠ 10) (second_inj (congrArg Prod.snd eq))
  simp [working,card_insert_of_notMem,h]

/-- End-to-end version with unordered sets of two-dimensional sites. -/
theorem identify_coordinates (a b : Bool) {P Q : Changes}
    (hp : P ∈ possible 6 9 3) (hq : Q ∈ possible 6 9 3)
    (h : ∀ u v, intensity (editedMask (sheet (initial a)) P) u v =
      intensity (editedMask (sheet (initial b)) Q) u v) :
    (a = b ∧ P = Q) ∨ (P = ∅ ∧ Q = ∅) := by
  obtain ⟨E,he,rfl⟩ := covered_label (b:=a) hp
  obtain ⟨G,hg,rfl⟩ := covered_label (b:=b) hq
  rw [← toggles a (label_iff.mp he).1,← toggles b (label_iff.mp hg).1] at h
  rcases identify_three he hg h with eq|e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact .inl ⟨rfl,rfl⟩
  · change E = ∅ ∧ G = ∅ at e
    simp [cells,e.1,e.2]

/-- All positive returns through four edits, including their exact
cardinalities and the tests with matched contacts and opposite states. -/
theorem result10 :
    (∀ a ∈ labels 3, ∀ b ∈ labels 3, sameLight a b → a = b ∨ a.2 = ∅ ∧ b.2 = ∅) ∧
    (∀ E G, ReturnPair E G ↔ (E,G) ∈ twins) ∧ twins.card = 12 ∧
    (∀ E G, (E,G) ∈ twins → E.card = 4 ∧ G.card = 4) ∧
    (∀ E G, ReturnPair E G ∧ Keeps E G ↔ (E,G) ∈ working) ∧ working.card = 2 :=
  ⟨fun _ a _ b => identify_three a b, fun _ _ => returned, twins_card,
    fun _ _ => sizes, fun _ _ => keeps_iff, working_card⟩

end Diffraction.Returns
