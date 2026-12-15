import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2444_0_0 : evaluate ⟨4,6,1⟩ ⟨3,2,1⟩ plan2444 0 0 = true := by decide +kernel
theorem block2445_0_0 : evaluate ⟨4,6,1⟩ ⟨3,3,1⟩ plan2445 0 0 = true := by decide +kernel
theorem block2446_0_0 : evaluate ⟨4,6,1⟩ ⟨3,4,1⟩ plan2446 0 0 = true := by decide +kernel
theorem block2447_0_0 : evaluate ⟨4,6,1⟩ ⟨3,5,1⟩ plan2447 0 0 = true := by decide +kernel
theorem block2521_0_0 : evaluate ⟨4,6,1⟩ ⟨4,3,1⟩ plan2521 0 0 = true := by decide +kernel
theorem block2591_0_0 : evaluate ⟨4,6,1⟩ ⟨4,2,1⟩ plan2591 0 0 = true := by decide +kernel
theorem block2627_0_0 : evaluate ⟨4,6,1⟩ ⟨4,1,1⟩ plan2627 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
