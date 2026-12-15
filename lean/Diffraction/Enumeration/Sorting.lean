import Diffraction.Enumeration.Presentations

/-! Undoing the transverse sorting loses no mask sites and preserves
both slice tests and the corner-addition distance. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Manifest Grid Routing Finset
open Atlas (NeedsAxes)

variable {s : Shape} {A B : Routing.Mask Axis} {k : ℕ}

theorem ordered_inside (h : A ⊆ box (dims s)) :
    orderedMask s A ⊆ box (dims (orderedShape s)) := by
  rw [dims_order]
  refine image_subset_iff.mpr fun p hp => mem_box.mpr fun i => ?_
  simpa [reframe_apply] using mem_box.mp (h hp) (order s i)

theorem unsort (s : Shape) (A : Routing.Mask Axis) :
    (orderedMask s A).image (reframe (order s).symm 0) = A := by
  rw [orderedMask,image_image]
  have e : (reframe (order s).symm 0 : Point Axis → Point Axis) ∘
      (reframe (order s) 0 : Point Axis → Point Axis) = id := by
    funext p i
    simp [reframe_apply]
  rw [e,image_id]

theorem subbox_unsort (s : Shape) : Subbox (orderedShape s) s (order s).symm 0 := by
  refine ⟨(order s).symm_apply_eq.mpr (order_fixed s).symm,rfl,rfl,?_⟩
  intro p hp
  rw [dims_order]
  apply mem_box.mpr
  intro i
  simpa [reframe_inv] using mem_box.mp hp (order s i)

theorem order_robust (h : Robust 0 (dims s) A B) :
    Robust 0 (dims (orderedShape s)) (orderedMask s A) (orderedMask s B) := by
  have u := subbox_order s
  apply h.reframe (w':=dims (orderedShape s)) u.fixed u.left rfl _ _ u.inside
  · rw [dims_order]; exact fun i => h.positive (order s i)
  · exact ordered_inside (union_subset h.insideA h.insideB)

theorem order_axes :
    NeedsAxes s A k ↔ NeedsAxes (orderedShape s) (orderedMask s A) k := by
  refine ⟨fun e => (subbox_order s).axes e,?_⟩
  intro e
  simpa only [unsort] using (subbox_unsort s).axes e

theorem order_corner (h : Robust 0 (dims s) A B) :
    gap 0 Corner (dims s) B = gap 0 Corner (dims (orderedShape s)) (orderedMask s B) := by
  refine le_antisymm ((subbox_order s).corner h (order_robust h)) ?_
  have old : Robust 0 (dims s)
      ((orderedMask s A).image (reframe (order s).symm 0))
      ((orderedMask s B).image (reframe (order s).symm 0)) := by
    rw [unsort,unsort]
    exact h
  simpa only [unsort] using (subbox_unsort s).corner (order_robust h) old

def Represented (s : Shape) (A B : Routing.Mask Axis) (x : Atlas.Entry) : Prop :=
  Atlas.Presents (orderedShape s) (orderedMask s A) (orderedMask s B) x

theorem Exhaustive.represented_iff (cert : Exhaustive)
    (ha : A ⊆ box (dims s)) (hb : B ⊆ box (dims s))
    (small : s.volume ≤ if min s.height s.depth = 1 then 55 else 72) :
    (Robust 0 (dims s) A B ∧ Joint (dims s) A B) ↔ ∃! x, Represented s A B x := by
  have eq := cert.classification_iff (ordered_inside ha) (ordered_inside hb) (ordered_case s)
    ((volume_order s).le.trans small)
  refine ⟨fun h => eq.mp (robust_order h.1 h.2),?_⟩
  intro h
  obtain ⟨r,j⟩ := eq.mpr h
  have t := r.permute j (subbox_unsort s).fixed
  have inv : dims (orderedShape s) ∘ (order s).symm = dims s := by
    rw [dims_order]
    funext i
    simp
  rwa [inv,unsort,unsort] at t

end Diffraction.Enumeration

