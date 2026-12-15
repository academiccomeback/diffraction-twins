import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 5, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1904_0_0 : evaluate ⟨6,5,1⟩ ⟨3,2,1⟩ plan1904 0 0 = true := by decide +kernel
theorem block1905_0_0 : evaluate ⟨6,5,1⟩ ⟨5,4,1⟩ plan1905 0 0 = true := by decide +kernel
theorem block2108_0_0 : evaluate ⟨6,5,1⟩ ⟨3,3,1⟩ plan2108 0 0 = true := by decide +kernel
theorem block2109_0_0 : evaluate ⟨6,5,1⟩ ⟨4,2,1⟩ plan2109 0 0 = true := by decide +kernel
theorem block2110_0_0 : evaluate ⟨6,5,1⟩ ⟨4,3,1⟩ plan2110 0 0 = true := by decide +kernel
theorem block2111_0_0 : evaluate ⟨6,5,1⟩ ⟨4,4,1⟩ plan2111 0 0 = true := by decide +kernel
theorem block2112_0_0 : evaluate ⟨6,5,1⟩ ⟨5,3,1⟩ plan2112 0 0 = true := by decide +kernel
theorem block2228_0_0 : evaluate ⟨6,5,1⟩ ⟨4,1,1⟩ plan2228 0 0 = true := by decide +kernel
theorem block2297_0_0 : evaluate ⟨6,5,1⟩ ⟨3,4,1⟩ plan2297 0 0 = true := by decide +kernel
theorem block2298_0_0 : evaluate ⟨6,5,1⟩ ⟨5,2,1⟩ plan2298 0 0 = true := by decide +kernel
theorem block2493_0_0 : evaluate ⟨6,5,1⟩ ⟨3,5,1⟩ plan2493 0 0 = true := by decide +kernel
theorem block2501_0_0 : evaluate ⟨6,5,1⟩ ⟨5,1,1⟩ plan2501 0 0 = true := by decide +kernel
theorem block2502_0_0 : evaluate ⟨6,5,1⟩ ⟨6,2,1⟩ plan2502 0 0 = true := by decide +kernel
theorem block2616_0_0 : evaluate ⟨6,5,1⟩ ⟨6,1,1⟩ plan2616 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
