import Diffraction.Atlas.Orient

set_option autoImplicit false
namespace Diffraction.Atlas
open Enumeration.Manifest

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem sort0 : check ⟨5,6,2⟩ = true := by decide +kernel
theorem sort1 : check ⟨5,7,2⟩ = true := by decide +kernel
theorem sort2 : check ⟨5,11,1⟩ = true := by decide +kernel
theorem sort3 : check ⟨6,4,3⟩ = true := by decide +kernel
theorem sort4 : check ⟨6,5,2⟩ = true := by decide +kernel
theorem sort5 : check ⟨6,6,2⟩ = true := by decide +kernel
theorem sort6 : check ⟨6,9,1⟩ = true := by decide +kernel
theorem sort7 : check ⟨7,5,2⟩ = true := by decide +kernel
theorem sort8 : check ⟨8,3,3⟩ = true := by decide +kernel
theorem sort9 : check ⟨8,4,2⟩ = true := by decide +kernel
theorem sort10 : check ⟨9,4,2⟩ = true := by decide +kernel
theorem sort11 : check ⟨10,3,2⟩ = true := by decide +kernel
theorem sort12 : check ⟨11,3,2⟩ = true := by decide +kernel
theorem sort13 : check ⟨12,3,2⟩ = true := by decide +kernel

theorem checked_rotations : shapes.all check = true := by
  simp only [shapes,List.all_cons,List.all_nil,Bool.and_self,
    sort0, sort1, sort2, sort3, sort4, sort5, sort6, sort7, sort8, sort9, sort10, sort11, sort12, sort13]

end Diffraction.Atlas
