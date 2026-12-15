import Diffraction.Atlas.Numbers
import Diffraction.Concrete

set_option autoImplicit false
namespace Diffraction.Atlas
open Enumeration.Manifest

/-- Count the pairs i < j giving the specified electrical outcome. -/
def twice (s : Shape) (m : ℕ) (want : Bool) :=
  total (fun j => total (fun i =>
    if test s .face (m ^^^ (bit i ||| bit j)) == want then 1 else 0) j) s.volume

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem break54 : twice ⟨6,9,1⟩ pa false = 18 := by decide +kernel
theorem start54 : twice ⟨6,9,1⟩ pb true = 27 := by decide +kernel
theorem break70 : twice ⟨7,5,2⟩ fa false = 55 := by decide +kernel
theorem start70 : twice ⟨7,5,2⟩ fb true = 49 := by decide +kernel

end Diffraction.Atlas
