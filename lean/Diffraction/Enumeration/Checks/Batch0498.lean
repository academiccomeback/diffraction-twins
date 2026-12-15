import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2369_0_0 : evaluate ⟨8,3,3⟩ ⟨8,1,1⟩ plan2369 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
