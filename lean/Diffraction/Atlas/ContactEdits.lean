import Diffraction.Atlas.Closing

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! The two sources agree at the electrodes. This forces the symmetric
differences to have identical electrode parts exactly when the edited
contacts still agree. The interior parts are unconstrained by this test. -/

def electrodes (s : Shape) := pixels s (P25.boundary s)
def interior (s : Shape) := box (dims s) \ electrodes s
def faceEdits (s : Shape) (A P : Routing.Mask Axis) := patch A P ∩ electrodes s
def inEdits (s : Shape) (A P : Routing.Mask Axis) := patch A P ∩ interior s

variable {A B P Q : Routing.Mask Axis} {s : Shape} {p : Point Axis} {x : Entry}

theorem electrode_iff : p ∈ electrodes s ↔
    p ∈ box (dims s) ∧ (p 0 = 0 ∨ p 0 + 1 = dims s 0) := by
  simp only [electrodes,P25.boundary,in_or,left_iff,right_iff,and_or_left]

theorem same_toggles (u : Match 0 (dims s) A B)
    (hp : P ⊆ box (dims s)) (hq : Q ⊆ box (dims s)) :
    Match 0 (dims s) P Q ↔ faceEdits s A P = faceEdits s B Q := by
  constructor
  · intro m
    ext p
    simp only [faceEdits,mem_inter,patch,mem_union,mem_sdiff]
    by_cases t : p ∈ electrodes s
    · have e := (electrode_iff.mp t).2
      rw [u p e,m p e]
    simp [t]
  intro eq p e
  by_cases v : p ∈ box (dims s)
  · have t : p ∈ electrodes s := electrode_iff.mpr ⟨v,e⟩
    have z : p ∈ faceEdits s A P ↔ p ∈ faceEdits s B Q := by rw [eq]
    simp only [faceEdits,mem_inter,t,and_true,patch,mem_union,mem_sdiff,u p e] at z
    tauto
  exact iff_of_false (fun a => v (hp a)) (fun b => v (hq b))

theorem separate_edits (a : A ⊆ box (dims s)) (u : P ⊆ box (dims s)) :
    distance A P = (faceEdits s A P).card + (inEdits s A P).card := by
  have dis : Disjoint (faceEdits s A P) (inEdits s A P) :=
    disjoint_left.mpr fun _ x y => (mem_sdiff.mp (mem_inter.mp y).2).2 (mem_inter.mp x).2
  have eq : patch A P = faceEdits s A P ∪ inEdits s A P := by
    ext p
    have t : p ∈ patch A P → p ∈ box (dims s) := fun hp => contained a u hp
    simp only [faceEdits,inEdits,interior,mem_sdiff,mem_union,mem_inter]
    tauto
  change (patch A P).card = _
  rw [eq,card_union_of_disjoint dis]

theorem split_sizes (h : x ∈ entries) (special : x.id = 82 ∨ x.id = 146) :
    (electrodes x.s).card = 24 ∧ (interior x.s).card = 48 ∧
    ∀ A, (perSide x.s A 8).card = 13613447560 := by
  have v : x.s = ⟨6,4,3⟩ ∨ x.s = ⟨6,6,2⟩ := by
    rcases special with a|a
    · left; rw [of_id h a (by decide) (by decide)];rfl
    right; rw [of_id h a (by decide) (by decide)];rfl
  have vol : x.s.volume = 72 := v.elim (fun e => e ▸ rfl) (fun e => e ▸ rfl)
  have ne : (electrodes x.s).card = 24 := by
    rw [electrodes,← mass_ok]
    rcases v with v|v <;> rw [v] <;> decide +kernel
  rw [interior,card_sdiff_of_subset (show electrodes x.s ⊆ _ from inside _ _),
    box_size,vol,ne]
  exact ⟨rfl,rfl,eight_inputs vol⟩

end Diffraction.Atlas
