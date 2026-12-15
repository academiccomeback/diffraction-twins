import Diffraction.Enumeration.Lower
import Diffraction.Atlas.Examples
import Diffraction.Recovery.DirectAtlas

/-! The two planar classes through area 55, and the minimum area under
the aligned unique-representation requirement. The coordinate model is
flattened only after the transverse dimensions have been put in order. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Manifest Grid Routing Finset

variable {s : Shape} {A B : Routing.Mask Axis}

def projectPlane (A : Routing.Mask Axis) : General.XY :=
  ∑ p ∈ A, General.dot (p 0) (p 1) 1

theorem image_project (w h m : ℕ) :
    Direct.image w h m = projectPlane (pixels ⟨w,h,1⟩ m) := by
  let t : Shape := ⟨w,h,1⟩
  have inj : Function.Injective (voxel t) := by
    intro i j e
    simpa only [pos_voxel] using congrArg (pos t) e
  rw [projectPlane,pixels,sum_image inj.injOn,Direct.image,Direct.marks,List.map_map,
    ← List.sum_toFinset _ (List.nodup_range.filter _)]
  refine sum_congr ?_ ?_
  · ext i
    simp only [List.mem_toFinset,List.mem_filter,List.mem_range,mem_filter,mem_range,
      Shape.volume,mul_one,bit_iff]
  · intro i hi
    have lt := mem_range.mp (mem_filter.mp hi).1
    rw [Shape.volume,mul_one,mul_comm] at lt
    have hw : 0 < w := Nat.pos_of_ne_zero (fun e => by simp [e] at lt)
    have iy : i / w < h := (Nat.div_lt_iff_lt_mul hw).mpr lt
    simp only [Function.comp_apply,Direct.pos,voxel,t,xyz_x,xyz_y,Nat.mod_eq_of_lt iy]

theorem image_code (ha : A ⊆ box (dims s)) (flat : s.depth = 1) :
    Direct.image s.width s.height (encode s A) = projectPlane A := by
  rw [image_project,show (⟨s.width,s.height,1⟩ : Shape) = s by rw [← flat],pixels_encode ha]

def AlignedPlanar (s : Shape) (A B : Routing.Mask Axis) : Prop :=
  Planar s ∧ Direct.Aligned (projectPlane (orderedMask s A)) (projectPlane (orderedMask s B))

set_option maxRecDepth 16384
private theorem first_two :
    Atlas.entries.all (fun x => decide (x.s.volume ≤ 55 → x.id = 1 ∨ x.id = 2)) = true := by
  decide +kernel

theorem small_entry {x : Atlas.Entry} (h : x ∈ Atlas.entries) (small : x.s.volume ≤ 55) :
    x = Atlas.get 1 ∨ x = Atlas.get 2 := by
  have e := of_decide_eq_true (List.all_eq_true.mp first_two x h) small
  exact e.imp (fun i => Atlas.of_id h i (by decide) (by decide))
    (fun i => Atlas.of_id h i (by decide) (by decide))

def PlanarClasses (s : Shape) (A B : Routing.Mask Axis) : Prop :=
  (s = ⟨6,9,1⟩ ∧ Atlas.Presents s A B (Atlas.get 1)) ∨
  (s = ⟨5,11,1⟩ ∧ Atlas.Presents s A B (Atlas.get 2))

theorem slim_aligned : AlignedPlanar ⟨5,11,1⟩ (pixels ⟨5,11,1⟩ sa) (pixels ⟨5,11,1⟩ sb) := by
  refine ⟨rfl,?_⟩
  have e : (⟨5,11,1⟩ : Shape).depth ≤ (⟨5,11,1⟩ : Shape).height := by decide
  rw [orderedMask_eq e,orderedMask_eq e,← image_project,← image_project]
  exact Direct.slim_aligned

namespace Exhaustive
variable (cert : Exhaustive)
include cert

theorem plane_class (h : Robust 0 (dims s) A B) (flat : s.depth = 1) (small : s.volume ≤ 55) :
    PlanarClasses s A B := by
  have le : s.depth ≤ s.height := flat.le.trans h.extents.2.1
  have plane : Planar s := (min_eq_right le).trans flat
  have tight := ((cert.lower_bounds h).planar plane).2 small
  obtain ⟨x,hx,-⟩ := cert.classified h tight le (by rwa [if_pos flat])
  rcases small_entry hx.1 (by rwa [hx.2.1]) with rfl|rfl
  · exact .inl ⟨hx.2.1.symm,hx⟩
  · exact .inr ⟨hx.2.1.symm,hx⟩

theorem planar_classes (h : Robust 0 (dims s) A B) (flat : Planar s) (small : s.volume ≤ 55) :
    PlanarClasses (orderedShape s) (orderedMask s A) (orderedMask s B) := by
  have tight := ((cert.lower_bounds h).planar flat).2 small
  exact cert.plane_class (robust_order h tight).1 flat ((volume_order s).le.trans small)

theorem aligned_lower (h : Robust 0 (dims s) A B) (aligned : AlignedPlanar s A B) :
    55 ≤ s.volume := by
  by_contra! low
  obtain ⟨flat,al⟩ := aligned
  have tight := ((cert.lower_bounds h).planar flat).2 low.le
  obtain ⟨r,j⟩ := robust_order h tight
  have small := (volume_order s).le.trans low.le
  obtain ⟨eq,_⟩ | ⟨eq,_⟩ := cert.plane_class r flat small
  · have member := cert.lookup r j (ordered_case s) (by rwa [if_pos (show (orderedShape s).depth = 1 from flat)])
    rw [← image_code r.insideA flat,← image_code r.insideB flat] at al
    rw [eq] at member al
    exact Direct.plane_atlas_impossible member al
  · have e : s.volume = 55 := (volume_order s).symm.trans (congrArg Shape.volume eq)
    omega

end Exhaustive
end Diffraction.Enumeration

