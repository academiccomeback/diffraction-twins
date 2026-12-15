import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 3, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2548_0_0 : evaluate ⟨6,3,1⟩ ⟨3,2,1⟩ plan2548 0 0 = true := by decide +kernel
theorem block2549_0_0 : evaluate ⟨6,3,1⟩ ⟨4,2,1⟩ plan2549 0 0 = true := by decide +kernel
theorem block2550_0_0 : evaluate ⟨6,3,1⟩ ⟨5,2,1⟩ plan2550 0 0 = true := by decide +kernel
theorem block2579_0_0 : evaluate ⟨6,3,1⟩ ⟨4,1,1⟩ plan2579 0 0 = true := by decide +kernel
theorem block2611_0_0 : evaluate ⟨6,3,1⟩ ⟨3,3,1⟩ plan2611 0 0 = true := by decide +kernel
theorem block2615_0_0 : evaluate ⟨6,3,1⟩ ⟨5,1,1⟩ plan2615 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
