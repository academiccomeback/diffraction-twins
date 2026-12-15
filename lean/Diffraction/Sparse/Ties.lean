import Diffraction.Sparse.Reduction
import Diffraction.Sparse.Inputs2
import Diffraction.Sparse.Inputs149
import Diffraction.Sparse.Inputs150

set_option autoImplicit false
noncomputable section
namespace Diffraction.Sparse
open Atlas Optics
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Each projected tie is clean, is a false positive under the full
lag test, or appears on the printed list. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem tests2 : tests case2 ties2 = true := by decide +kernel
theorem tests149 : tests case149 ties149 = true := by decide +kernel
theorem tests150 : tests case150 ties150 = true := by decide +kernel

end Diffraction.Sparse
