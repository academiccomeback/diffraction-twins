import Diffraction.Atlas.Validation

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Unordered pairs of distinct locations, including contacts. -/
variable {s : Shape} {a i j : ℕ}

def pairs (s : Shape) := (box (dims s)).powersetCard 2

theorem box_size (s : Shape) : (box (dims s)).card = s.volume := by
  have e : (range s.volume).image (voxel s) = box (dims s) := by
    ext p
    rw [mem_image]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact voxel_mem (mem_range.mp hi)
    intro h
    exact ⟨_,mem_range.mpr (pos_lt h),voxel_pos h⟩
  rw [← e,card_image_of_injective _ (show Function.Injective (voxel s) from
    fun i j e => by simpa using congrArg (pos s) e),card_range]

theorem pairs_card (s : Shape) : (pairs s).card = s.volume.choose 2 := by
  rw [pairs,card_powersetCard,box_size]

theorem pair_iff (s : Shape) (i j k l : ℕ) (u : i < j) (v : k < l)
    (e : ({voxel s i, voxel s j} : Routing.Mask Axis) = {voxel s k,voxel s l}) :
    i = k ∧ j = l := by
  have f := congrArg (Finset.image (pos s)) e
  simp only [image_insert,image_singleton,pos_voxel] at f
  have hi : i ∈ ({k,l} : Finset ℕ) := f ▸ (show i ∈ ({i,j} : Finset ℕ) by simp)
  have hj : j ∈ ({k,l} : Finset ℕ) := f ▸ (show j ∈ ({i,j} : Finset ℕ) by simp)
  simp only [mem_insert,mem_singleton] at hi hj
  omega

theorem pairs_sum (s : Shape) (f : Routing.Mask Axis → ℕ) :
    (∑ E ∈ pairs s, f E) =
      ∑ j ∈ range s.volume, ∑ i ∈ range j, f {voxel s i,voxel s j} := by
  symm
  rw [sum_sigma' (σ:=fun _ => ℕ)]
  apply sum_bij (fun a _ => ({voxel s a.2,voxel s a.1} : Routing.Mask Axis))
  · rintro ⟨j,i⟩ h
    obtain ⟨hj,hi⟩ := mem_sigma.mp h
    have a : j < s.volume := mem_range.mp hj
    have b : i < j := mem_range.mp hi
    have ne : voxel s i ≠ voxel s j := fun e => b.ne (by simpa using congrArg (pos s) e)
    exact mem_powersetCard.mpr ⟨insert_subset (voxel_mem (b.trans a))
      (singleton_subset_iff.mpr (voxel_mem a)),card_eq_two.mpr ⟨_,_,ne,rfl⟩⟩
  · rintro ⟨j,i⟩ u ⟨l,k⟩ v eq
    obtain ⟨rfl,rfl⟩ := pair_iff s i j k l
      (mem_range.mp (mem_sigma.mp u).2) (mem_range.mp (mem_sigma.mp v).2) eq
    rfl
  · intro E he
    obtain ⟨sub,n⟩ := mem_powersetCard.mp he
    obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp n
    have u := sub (mem_insert_self _ _)
    have v := sub (mem_insert_of_mem (mem_singleton_self _))
    rcases lt_or_gt_of_ne (show pos s p ≠ pos s q from fun e => ne (pos_inj u v e)) with a|a
    · exact ⟨⟨pos s q,pos s p⟩,mem_sigma.mpr ⟨mem_range.mpr (pos_lt v),mem_range.mpr a⟩,
        by simp only [voxel_pos u,voxel_pos v]⟩
    exact ⟨⟨pos s p,pos s q⟩,mem_sigma.mpr ⟨mem_range.mpr (pos_lt u),mem_range.mpr a⟩,
      by simp only [voxel_pos u,voxel_pos v,pair_comm q p]⟩
  · exact fun _ _ => rfl

def switch (A E : Routing.Mask Axis) := (A \ E) ∪ (E \ A)

theorem edited_two (u : i < j) (v : j < s.volume) :
    switch (pixels s a) {voxel s i,voxel s j} = pixels s (a ^^^ (bit i ||| bit j)) := by
  have h : pixels s (bit i ||| bit j) = {voxel s i,voxel s j} := by
    ext p
    simp only [in_or,pixels_one (u.trans v),pixels_one v,mem_insert,mem_singleton]
  rw [change_count,h]
  rfl

open scoped Classical in
def editSets (s : Shape) (A : Routing.Mask Axis) (want : Bool) :=
  (pairs s).filter fun E => (Cross 0 Face (dims s) (switch A E) ↔ want = true)

end Diffraction.Atlas
