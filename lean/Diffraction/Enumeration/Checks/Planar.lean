import Diffraction.Enumeration.Checks.Plane00
import Diffraction.Enumeration.Checks.Plane01
import Diffraction.Enumeration.Checks.Plane02
import Diffraction.Enumeration.Checks.Plane03
import Diffraction.Enumeration.Checks.Plane04
import Diffraction.Enumeration.Checks.Plane05
import Diffraction.Enumeration.Checks.Plane06

/-! Membership in the atlas for every shape in this part of the manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix Manifest

theorem allPlanar : Cases (boxes false 1 55) := by
  rw [show boxes false 1 55 =
    [⟨4,4,1⟩,⟨4,5,1⟩,⟨4,6,1⟩,⟨4,7,1⟩,⟨4,8,1⟩,⟨4,9,1⟩,⟨4,10,1⟩,⟨4,11,1⟩,⟨4,12,1⟩,⟨4,13,1⟩,⟨5,4,1⟩,⟨5,5,1⟩,⟨5,6,1⟩,⟨5,7,1⟩,⟨5,8,1⟩,⟨5,9,1⟩,⟨5,10,1⟩,⟨5,11,1⟩,⟨6,3,1⟩,⟨6,4,1⟩,⟨6,5,1⟩,⟨6,6,1⟩,⟨6,7,1⟩,⟨6,8,1⟩,⟨6,9,1⟩,⟨7,3,1⟩,⟨7,4,1⟩,⟨7,5,1⟩,⟨7,6,1⟩,⟨7,7,1⟩,⟨8,3,1⟩,⟨8,4,1⟩,⟨8,5,1⟩,⟨8,6,1⟩,⟨9,3,1⟩,⟨9,4,1⟩,⟨9,5,1⟩,⟨9,6,1⟩,⟨10,3,1⟩,⟨10,4,1⟩,⟨10,5,1⟩,⟨11,3,1⟩,⟨11,4,1⟩,⟨11,5,1⟩,⟨12,3,1⟩,⟨12,4,1⟩,⟨13,3,1⟩,⟨13,4,1⟩,⟨14,3,1⟩,⟨15,3,1⟩,⟨16,3,1⟩,⟨17,3,1⟩,⟨18,3,1⟩] by decide +kernel]
  exact (cons_case done4x4x1
    (cons_case done4x5x1
    (cons_case done4x6x1
    (cons_case done4x7x1
    (cons_case done4x8x1
    (cons_case done4x9x1
    (cons_case done4x10x1
    (cons_case done4x11x1
    (cons_case done4x12x1
    (cons_case done4x13x1
    (cons_case done5x4x1
    (cons_case done5x5x1
    (cons_case done5x6x1
    (cons_case done5x7x1
    (cons_case done5x8x1
    (cons_case done5x9x1
    (cons_case done5x10x1
    (cons_case done5x11x1
    (cons_case done6x3x1
    (cons_case done6x4x1
    (cons_case done6x5x1
    (cons_case done6x6x1
    (cons_case done6x7x1
    (cons_case done6x8x1
    (cons_case done6x9x1
    (cons_case done7x3x1
    (cons_case done7x4x1
    (cons_case done7x5x1
    (cons_case done7x6x1
    (cons_case done7x7x1
    (cons_case done8x3x1
    (cons_case done8x4x1
    (cons_case done8x5x1
    (cons_case done8x6x1
    (cons_case done9x3x1
    (cons_case done9x4x1
    (cons_case done9x5x1
    (cons_case done9x6x1
    (cons_case done10x3x1
    (cons_case done10x4x1
    (cons_case done10x5x1
    (cons_case done11x3x1
    (cons_case done11x4x1
    (cons_case done11x5x1
    (cons_case done12x3x1
    (cons_case done12x4x1
    (cons_case done13x3x1
    (cons_case done13x4x1
    (cons_case done14x3x1
    (cons_case done15x3x1
    (cons_case done16x3x1
    (cons_case done17x3x1
    (cons_case done18x3x1
    nil_cases)))))))))))))))))))))))))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
