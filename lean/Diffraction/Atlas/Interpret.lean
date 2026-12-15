import Diffraction.Atlas.Exceptional
import Diffraction.Atlas.Radii

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! The printed cardinalities count actual pairs of coordinate sets.
This bridge uses the inverse law for the bit representation on both
sides. An arbitrary mask outside the box cannot satisfy Optical. -/

abbrev Coordinates := Routing.Mask Axis × Routing.Mask Axis
def unpack (x : Entry) (p : Pair) : Coordinates := (pixels x.s p.1,pixels x.s p.2)

def allReturns (x : Entry) := (hits x.id).toFinset.image (unpack x)
def workingReturns (x : Entry) :=
  ((hits x.id).filter (accepted x)).toFinset.image (unpack x)

variable {x : Entry} {P Q : Routing.Mask Axis}

theorem unpack_injective (h : x ∈ entries) :
    Set.InjOn (unpack x) ↑(hits x.id).toFinset := by
  intro p mp q mq eq
  have t := (summary h).valid p (List.mem_toFinset.mp mp)
  have u := (summary h).valid q (List.mem_toFinset.mp mq)
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  exact Prod.ext (by rw [← encode_pixels t.left,← encode_pixels u.left,a])
    (by rw [← encode_pixels t.right,← encode_pixels u.right,b])

theorem actual_count (h : x ∈ entries) :
    (allReturns x).card = (hits x.id).length ∧
    (workingReturns x).card = retained x.id := by
  have s := summary h
  have inj := unpack_injective h
  have sub : Set.InjOn (unpack x) ↑((hits x.id).filter (accepted x)).toFinset := by
    apply inj.mono
    intro p hp
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
  rw [allReturns,workingReturns,card_image_iff.mpr inj,card_image_iff.mpr sub,
      List.toFinset_card_of_nodup s.distinct,
      List.toFinset_card_of_nodup (s.distinct.filter _),s.count]
  exact ⟨rfl,rfl⟩

theorem actual_iff (h : x ∈ entries) (c : Covers x) :
    (P,Q) ∈ allReturns x ↔ Optical x (radius x.id) P Q := by
  constructor
  · intro m
    obtain ⟨p,mem,eq⟩ := mem_image.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ((summary h).valid p (List.mem_toFinset.mp mem)).matchPower
  intro o
  exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (c o),
    Prod.ext (pixels_encode o.insideP) (pixels_encode o.insideQ)⟩

theorem working_iff (h : x ∈ entries) (c : Covers x) :
    (P,Q) ∈ workingReturns x ↔ Constrained x (radius x.id) P Q := by
  constructor
  · intro m
    obtain ⟨p,mem,eq⟩ := mem_image.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have v := List.mem_toFinset.mp mem
    exact (retained_iff h (List.mem_filter.mp v).1).mp v
  intro o
  have v := (retained_iff h (c o.1)).mpr (by
    simp only [pixels_encode o.1.insideP,pixels_encode o.1.insideQ]
    exact o)
  exact mem_image.mpr ⟨_,List.mem_toFinset.mpr v,
    Prod.ext (pixels_encode o.1.insideP) (pixels_encode o.1.insideQ)⟩

theorem located (h : x ∈ entries) : 1 ≤ x.id ∧ x.id ≤ 262 := by
  have m : x.id ∈ entries.map Entry.id := List.mem_map.mpr ⟨_,h,rfl⟩
  rw [sequential] at m
  obtain ⟨n,t,e⟩ := List.mem_map.mp m
  have := List.mem_range.mp t
  omega

/-- The first admissible return is greater than the first optical
return at precisely the two classes singled out on page 25. -/
theorem discrepancy (h : x ∈ entries) :
    radius x.id < target x.id ↔ x.id = 82 ∨ x.id = 146 := by
  have m := (summary h).possible
  unfold target
  split_ifs <;> omega

end Diffraction.Atlas
