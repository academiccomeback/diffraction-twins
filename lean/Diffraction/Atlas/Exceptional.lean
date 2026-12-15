import Diffraction.Atlas.TwoRadii
import Diffraction.Atlas.TwoSets
import Diffraction.Atlas.P25Lower

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Independent input count for a single side. A subset of the box
is the disjoint union of its selected contacts and its selected
interior sites. The distance bound applies before comparing the two
sides and before excluding the clean pair. -/

def subsets (s : Shape) (k : ℕ) :=
  (range (k+1)).biUnion fun j => (box (dims s)).powersetCard j

theorem subsets_spec {s : Shape} {k : ℕ} {E : Routing.Mask Axis} :
    E ∈ subsets s k ↔ E ⊆ box (dims s) ∧ E.card ≤ k := by
  simp only [subsets,mem_biUnion,mem_range,mem_powersetCard]
  exact ⟨fun ⟨_,l,i,e⟩ => ⟨i,by omega⟩,
    fun ⟨h,g⟩ => ⟨_,Nat.lt_succ_of_le g,h,rfl⟩⟩

theorem subsets_card (s : Shape) (k : ℕ) :
    (subsets s k).card = ∑ j ∈ range (k+1), s.volume.choose j := by
  rw [subsets,card_biUnion]
  · simp only [card_powersetCard,box_size]
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ x y =>
    ne ((mem_powersetCard.mp x).2.symm.trans (mem_powersetCard.mp y).2)

def patch (A E : Routing.Mask Axis) := (A \ E) ∪ (E \ A)

theorem inverse_patch (A E : Routing.Mask Axis) : patch A (patch A E) = E := by
  ext p
  simp only [patch,mem_union,mem_sdiff]
  tauto

theorem contained {s : Shape} {A E : Routing.Mask Axis} (u : A ⊆ box (dims s))
    (v : E ⊆ box (dims s)) : patch A E ⊆ box (dims s) :=
  union_subset ((sdiff_subset).trans u) ((sdiff_subset).trans v)

def perSide (s : Shape) (A : Routing.Mask Axis) (k : ℕ) := (subsets s k).image (patch A)

theorem perSide_spec {s : Shape} {A P : Routing.Mask Axis} {k : ℕ} (u : A ⊆ box (dims s)) :
    P ∈ perSide s A k ↔ P ⊆ box (dims s) ∧ distance A P ≤ k := by
  rw [perSide,mem_image]
  constructor
  · rintro ⟨E,h,rfl⟩
    obtain ⟨v,c⟩ := subsets_spec.mp h
    exact ⟨contained u v,show (patch A (patch A E)).card ≤ k by rw [inverse_patch];exact c⟩
  rintro ⟨v,f⟩
  exact ⟨_,subsets_spec.mpr ⟨contained u v,f⟩,inverse_patch _ _⟩

theorem perSide_count (s : Shape) (A : Routing.Mask Axis) (k : ℕ) :
    (perSide s A k).card = ∑ j ∈ range (k+1), s.volume.choose j := by
  rw [perSide,card_image_of_injective,subsets_card]
  exact Function.LeftInverse.injective (inverse_patch A)

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem eight_inputs {s : Shape} (v : s.volume = 72) (A : Routing.Mask Axis) :
    (perSide s A 8).card = 13613447560 := by
  rw [perSide_count,v]
  decide +kernel

theorem result82 : ConstrainedRadius (get 82) 9 :=
  lower_bound (exclusion82 (get_mem _ (by decide)) (id_at 82 (by decide) (by decide)))
    ⟨_,_,nine⟩

theorem result146 : ConstrainedRadius (get 146) 10 :=
  lower_bound (exclusion146 (get_mem _ (by decide)) (id_at 146 (by decide) (by decide)))
    ⟨_,_,ten⟩

end Diffraction.Atlas
