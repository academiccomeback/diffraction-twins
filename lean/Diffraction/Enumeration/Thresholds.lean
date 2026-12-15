import Diffraction.Enumeration.Planar

/-! Exact minimum areas and volumes. The sets of attainable sizes allow
arbitrarily large boxes, including empty external rows and layers. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Manifest Grid Routing
open Atlas (NeedsAxes)

def sizes (p : Shape → Routing.Mask Axis → Routing.Mask Axis → Prop) : Set ℕ :=
  {n | ∃ s A B, s.volume = n ∧ Robust 0 (dims s) A B ∧ p s A B}

def spatialAxes (k : ℕ) (s : Shape) (A _ : Routing.Mask Axis) : Prop :=
  Spatial s ∧ NeedsAxes s A k

def spatialCorners (s : Shape) (_ B : Routing.Mask Axis) : Prop :=
  Spatial s ∧ 2 ≤ gap 0 Corner (dims s) B

structure ExactMinima : Prop where
  plane : IsLeast (sizes fun s _ _ => Planar s) 54
  aligned : IsLeast (sizes AlignedPlanar) 55
  spatial : IsLeast (sizes fun s _ _ => Spatial s) 60
  pristine : IsLeast (sizes (spatialAxes 0)) 64
  edited : IsLeast (sizes (spatialAxes 1)) 70
  corners : IsLeast (sizes spatialCorners) 72

theorem Exhaustive.minima (cert : Exhaustive) : ExactMinima := by
  constructor
  · refine ⟨⟨⟨6,9,1⟩,_,_,rfl,Atlas.area54.1,rfl⟩,?_⟩
    rintro n ⟨s,A,B,rfl,h,p⟩
    exact ((cert.lower_bounds h).planar p).1
  · refine ⟨⟨⟨5,11,1⟩,_,_,rfl,Atlas.area55.1,slim_aligned⟩,?_⟩
    rintro n ⟨s,A,B,rfl,h,p⟩
    exact cert.aligned_lower h p
  · refine ⟨⟨⟨6,5,2⟩,_,_,rfl,Atlas.volume60.1,le_rfl⟩,?_⟩
    rintro n ⟨s,A,B,rfl,h,p⟩
    exact ((cert.lower_bounds h).spatial p).1
  · refine ⟨⟨⟨8,4,2⟩,_,_,rfl,Atlas.volume64.1,le_rfl,Atlas.axes64⟩,?_⟩
    rintro n ⟨s,A,B,rfl,h,p,a⟩
    exact ((cert.lower_bounds h).pristine p a).1
  · refine ⟨⟨⟨7,5,2⟩,_,_,rfl,Atlas.volume70.1,le_rfl,Atlas.axes70⟩,?_⟩
    rintro n ⟨s,A,B,rfl,h,p,a⟩
    exact ((cert.lower_bounds h).edited p a).1
  · refine ⟨⟨⟨6,6,2⟩,_,_,rfl,Atlas.volume72.1,le_rfl,Atlas.corners72⟩,?_⟩
    rintro n ⟨s,A,B,rfl,h,p,c⟩
    exact ((cert.lower_bounds h).corners p c).1

end Diffraction.Enumeration

