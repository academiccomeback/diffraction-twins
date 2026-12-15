import Diffraction.Enumeration.Checks.Space00
import Diffraction.Enumeration.Checks.Space01
import Diffraction.Enumeration.Checks.Space02

/-! Membership in the atlas for every shape in this part of the manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix Manifest

theorem allSmall : Cases (boxes true 1 63) := by
  rw [show boxes true 1 63 =
    [⟨4,2,2⟩,⟨4,3,2⟩,⟨4,3,3⟩,⟨4,4,2⟩,⟨4,4,3⟩,⟨4,5,2⟩,⟨4,5,3⟩,⟨4,6,2⟩,⟨4,7,2⟩,⟨5,2,2⟩,⟨5,3,2⟩,⟨5,3,3⟩,⟨5,4,2⟩,⟨5,4,3⟩,⟨5,5,2⟩,⟨5,6,2⟩,⟨6,2,2⟩,⟨6,3,2⟩,⟨6,3,3⟩,⟨6,4,2⟩,⟨6,5,2⟩,⟨7,2,2⟩,⟨7,3,2⟩,⟨7,3,3⟩,⟨7,4,2⟩,⟨8,2,2⟩,⟨8,3,2⟩,⟨9,2,2⟩,⟨9,3,2⟩,⟨10,2,2⟩,⟨10,3,2⟩,⟨11,2,2⟩,⟨12,2,2⟩,⟨13,2,2⟩,⟨14,2,2⟩,⟨15,2,2⟩] by decide +kernel]
  exact (cons_case done4x2x2
    (cons_case done4x3x2
    (cons_case done4x3x3
    (cons_case done4x4x2
    (cons_case done4x4x3
    (cons_case done4x5x2
    (cons_case done4x5x3
    (cons_case done4x6x2
    (cons_case done4x7x2
    (cons_case done5x2x2
    (cons_case done5x3x2
    (cons_case done5x3x3
    (cons_case done5x4x2
    (cons_case done5x4x3
    (cons_case done5x5x2
    (cons_case done5x6x2
    (cons_case done6x2x2
    (cons_case done6x3x2
    (cons_case done6x3x3
    (cons_case done6x4x2
    (cons_case done6x5x2
    (cons_case done7x2x2
    (cons_case done7x3x2
    (cons_case done7x3x3
    (cons_case done7x4x2
    (cons_case done8x2x2
    (cons_case done8x3x2
    (cons_case done9x2x2
    (cons_case done9x3x2
    (cons_case done10x2x2
    (cons_case done10x3x2
    (cons_case done11x2x2
    (cons_case done12x2x2
    (cons_case done13x2x2
    (cons_case done14x2x2
    (cons_case done15x2x2
    nil_cases))))))))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
