import Diffraction.Enumeration.Crop

/-! The finite search can be stated solely for jointly tight boxes in
sorted order. Its lower bounds apply without either restriction. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Manifest Grid Routing
open Atlas (NeedsAxes)

def Exhaustive : Prop :=
  ∀ (spatial : Bool) (s : Shape),
    s ∈ boxes spatial 1 (if spatial then 72 else 55) →
    ∀ {A B : Routing.Mask Axis}, Robust 0 (dims s) A B → Joint (dims s) A B →
      (encode s A,encode s B) ∈ Atlas.atlas s

def Bound (s : Shape) (A B : Routing.Mask Axis) (lo cutoff : ℕ) : Prop :=
  lo ≤ s.volume ∧ (s.volume ≤ cutoff → Joint (dims s) A B)

structure LowerBounds (s : Shape) (A B : Routing.Mask Axis) : Prop where
  planar : Planar s → Bound s A B 54 55
  spatial : Spatial s → Bound s A B 60 60
  pristine : Spatial s → NeedsAxes s A 0 → Bound s A B 64 64
  edited : Spatial s → NeedsAxes s A 1 → Bound s A B 70 70
  corners : Spatial s → 2 ≤ gap 0 Corner (dims s) B → Bound s A B 72 72

variable {s t : Shape} {A B C D : Routing.Mask Axis} {lo cutoff : ℕ}

theorem Reduction.bound (u : Reduction s A B t C D) (small : cutoff < lo + 4)
    (l : lo ≤ t.volume) : Bound s A B lo cutoff := by
  refine ⟨l.trans u.volume_le,?_⟩
  intro e
  exact u.no_padding.resolve_right (by omega)

theorem ordered_case (s : Shape) : (orderedShape s).depth ≤ (orderedShape s).height :=
  (min_le_left _ _).trans (le_max_left _ _)

namespace Exhaustive

variable (cert : Exhaustive)
include cert

theorem lookup (h : Robust 0 (dims s) A B) (joint : Joint (dims s) A B)
    (sort : s.depth ≤ s.height) (small : s.volume ≤ if s.depth = 1 then 55 else 72) :
    (encode s A,encode s B) ∈ Atlas.atlas s := by
  have bound := h.volume_pos
  have p := h.extents
  by_cases flat : s.depth = 1
  · have model : Model false (dims s) := by simp [Model,dims,flat]
    simp only [flat,↓reduceIte] at small
    apply cert false s _ h joint
    change s ∈ boxes false 1 55
    simpa only [shape_dims] using member_shape (lo:=1) (hi:=55) h model
      (by rwa [shape_dims]) (by rwa [shape_dims])
  · have model : Model true (dims s) := by
      simp only [Model,↓reduceIte,dims,xyz_y,xyz_z]
      omega
    simp only [flat,↓reduceIte] at small
    apply cert true s _ h joint
    change s ∈ boxes true 1 72
    simpa only [shape_dims] using member_shape (lo:=1) (hi:=72) h model
      (by rwa [shape_dims]) (by rwa [shape_dims])

theorem classified (h : Robust 0 (dims s) A B) (joint : Joint (dims s) A B)
    (sort : s.depth ≤ s.height) (small : s.volume ≤ if s.depth = 1 then 55 else 72) :
    ∃! x, Atlas.Presents s A B x :=
  (Atlas.unique_representative h.insideA h.insideB).mp (cert.lookup h joint sort small)

theorem sorted_bounds (h : Robust 0 (dims s) A B) (joint : Joint (dims s) A B)
    (sort : s.depth ≤ s.height) : Atlas.Bounds s A B := by
  by_cases small : s.volume ≤ if s.depth = 1 then 55 else 72
  · exact Atlas.bounds h.insideA h.insideB (cert.lookup h joint sort small)
  split at small <;> constructor <;> intros <;> omega

theorem tight_bounds (h : Robust 0 (dims s) A B) (joint : Joint (dims s) A B) :
    LowerBounds s A B := by
  have ⟨r,j⟩ := robust_order h joint
  have b := cert.sorted_bounds r j (ordered_case s)
  have u := subbox_order s
  refine ⟨fun p => ⟨?_,fun _ => joint⟩,fun p => ⟨?_,fun _ => joint⟩,
    fun p a => ⟨?_,fun _ => joint⟩,fun p a => ⟨?_,fun _ => joint⟩,
    fun p c => ⟨?_,fun _ => joint⟩⟩
  · exact (b.plane p).trans (volume_order s).le
  · exact (b.spatial p).trans (volume_order s).le
  · exact (b.pristine p (u.axes a)).trans (volume_order s).le
  · exact (b.allAxes p (u.axes a)).trans (volume_order s).le
  · exact (b.corners p (c.trans (u.corner h r))).trans (volume_order s).le

/-- Includes boxes beyond the finite search, padding on either side,
and both transverse axis orders. All ties are tight. -/
theorem lower_bounds (h : Robust 0 (dims s) A B) : LowerBounds s A B := by
  obtain ⟨t,C,D,u⟩ := reduce_box h
  have b := cert.tight_bounds u.robust u.joint
  rcases u.robust.kind with plane|space
  · have base := (b.planar plane).1
    have large (e : Spatial s) : 108 ≤ s.volume :=
      (Nat.mul_le_mul_left 2 base).trans (u.collapsed e plane)
    refine ⟨fun _ => u.bound (by decide) base,?_,?_,?_,?_⟩
    all_goals
      intro e
      have := large e
      intros
      unfold Bound
      exact ⟨by omega,fun _ => by omega⟩
  · refine ⟨?_,fun _ => u.bound (by decide) (b.spatial space).1,
      fun _ a => u.bound (by decide) (b.pristine space (u.axes 0 a)).1,
      fun _ a => u.bound (by decide) (b.edited space (u.axes 1 a)).1,
      fun _ c => u.bound (by decide) (b.corners space (c.trans u.corner)).1⟩
    intro bad
    have := u.floor_le
    unfold Planar at bad
    unfold Spatial at space
    omega

end Exhaustive
end Diffraction.Enumeration

