import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 4, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2604_0_0 : evaluate ⟨4,4,1⟩ ⟨3,2,1⟩ plan2604 0 0 = true := by decide +kernel
theorem block2605_0_0 : evaluate ⟨4,4,1⟩ ⟨3,3,1⟩ plan2605 0 0 = true := by decide +kernel
theorem block2634_0_0 : evaluate ⟨4,4,1⟩ ⟨4,1,1⟩ plan2634 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
