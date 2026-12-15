import Diffraction.Enumeration.Checks.Space00
import Diffraction.Enumeration.Checks.Space01
import Diffraction.Enumeration.Checks.Space02
import Diffraction.Enumeration.Checks.Larger00
import Diffraction.Enumeration.Checks.Larger01
import Diffraction.Enumeration.Checks.Larger02
import Diffraction.Enumeration.Checks.Larger03
import Diffraction.Enumeration.Checks.Larger04
import Diffraction.Enumeration.Checks.Larger05
import Diffraction.Enumeration.Checks.Larger06
import Diffraction.Enumeration.Checks.Larger07
import Diffraction.Enumeration.Checks.Larger08
import Diffraction.Enumeration.Checks.Larger09
import Diffraction.Enumeration.Checks.Larger10

/-! Membership in the atlas for every shape in this part of the manifest. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Diffraction.Enumeration.Matrix Manifest

theorem allSpatial : Cases (boxes true 1 72) := by
  rw [show boxes true 1 72 =
    [⟨4,2,2⟩,⟨4,3,2⟩,⟨4,3,3⟩,⟨4,4,2⟩,⟨4,4,3⟩,⟨4,4,4⟩,⟨4,5,2⟩,⟨4,5,3⟩,⟨4,6,2⟩,⟨4,6,3⟩,⟨4,7,2⟩,⟨4,8,2⟩,⟨4,9,2⟩,⟨5,2,2⟩,⟨5,3,2⟩,⟨5,3,3⟩,⟨5,4,2⟩,⟨5,4,3⟩,⟨5,5,2⟩,⟨5,6,2⟩,⟨5,7,2⟩,⟨6,2,2⟩,⟨6,3,2⟩,⟨6,3,3⟩,⟨6,4,2⟩,⟨6,4,3⟩,⟨6,5,2⟩,⟨6,6,2⟩,⟨7,2,2⟩,⟨7,3,2⟩,⟨7,3,3⟩,⟨7,4,2⟩,⟨7,5,2⟩,⟨8,2,2⟩,⟨8,3,2⟩,⟨8,3,3⟩,⟨8,4,2⟩,⟨9,2,2⟩,⟨9,3,2⟩,⟨9,4,2⟩,⟨10,2,2⟩,⟨10,3,2⟩,⟨11,2,2⟩,⟨11,3,2⟩,⟨12,2,2⟩,⟨12,3,2⟩,⟨13,2,2⟩,⟨14,2,2⟩,⟨15,2,2⟩,⟨16,2,2⟩,⟨17,2,2⟩,⟨18,2,2⟩] by decide +kernel]
  exact (cons_case done4x2x2
    (cons_case done4x3x2
    (cons_case done4x3x3
    (cons_case done4x4x2
    (cons_case done4x4x3
    (cons_case done4x4x4
    (cons_case done4x5x2
    (cons_case done4x5x3
    (cons_case done4x6x2
    (cons_case done4x6x3
    (cons_case done4x7x2
    (cons_case done4x8x2
    (cons_case done4x9x2
    (cons_case done5x2x2
    (cons_case done5x3x2
    (cons_case done5x3x3
    (cons_case done5x4x2
    (cons_case done5x4x3
    (cons_case done5x5x2
    (cons_case done5x6x2
    (cons_case done5x7x2
    (cons_case done6x2x2
    (cons_case done6x3x2
    (cons_case done6x3x3
    (cons_case done6x4x2
    (cons_case done6x4x3
    (cons_case done6x5x2
    (cons_case done6x6x2
    (cons_case done7x2x2
    (cons_case done7x3x2
    (cons_case done7x3x3
    (cons_case done7x4x2
    (cons_case done7x5x2
    (cons_case done8x2x2
    (cons_case done8x3x2
    (cons_case done8x3x3
    (cons_case done8x4x2
    (cons_case done9x2x2
    (cons_case done9x3x2
    (cons_case done9x4x2
    (cons_case done10x2x2
    (cons_case done10x3x2
    (cons_case done11x2x2
    (cons_case done11x3x2
    (cons_case done12x2x2
    (cons_case done12x3x2
    (cons_case done13x2x2
    (cons_case done14x2x2
    (cons_case done15x2x2
    (cons_case done16x2x2
    (cons_case done17x2x2
    (cons_case done18x2x2
    nil_cases))))))))))))))))))))))))))))))))))))))))))))))))))))

end Diffraction.Enumeration.Checks
