import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 5, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1383_0_0 : evaluate ⟨7,5,1⟩ ⟨3,2,1⟩ plan1383 0 0 = true := by decide +kernel
theorem block1384_0_0 : evaluate ⟨7,5,1⟩ ⟨6,4,1⟩ plan1384 0 0 = true := by decide +kernel
theorem block1627_0_0 : evaluate ⟨7,5,1⟩ ⟨4,1,1⟩ plan1627 0 0 = true := by decide +kernel
theorem block1650_0_0 : evaluate ⟨7,5,1⟩ ⟨4,2,1⟩ plan1650 0 0 = true := by decide +kernel
theorem block1651_0_0 : evaluate ⟨7,5,1⟩ ⟨5,4,1⟩ plan1651 0 0 = true := by decide +kernel
theorem block1811_0_0 : evaluate ⟨7,5,1⟩ ⟨3,3,1⟩ plan1811 0 0 = true := by decide +kernel
theorem block1812_0_0 : evaluate ⟨7,5,1⟩ ⟨4,3,1⟩ plan1812 0 0 = true := by decide +kernel
theorem block1813_0_0 : evaluate ⟨7,5,1⟩ ⟨5,3,1⟩ plan1813 0 0 = true := by decide +kernel
theorem block1814_0_0 : evaluate ⟨7,5,1⟩ ⟨6,3,1⟩ plan1814 0 0 = true := by decide +kernel
theorem block1910_0_0 : evaluate ⟨7,5,1⟩ ⟨4,4,1⟩ plan1910 0 0 = true := by decide +kernel
theorem block1911_0_0 : evaluate ⟨7,5,1⟩ ⟨5,2,1⟩ plan1911 0 0 = true := by decide +kernel
theorem block2082_0_0 : evaluate ⟨7,5,1⟩ ⟨4,5,1⟩ plan2082 0 0 = true := by decide +kernel
theorem block2089_0_0 : evaluate ⟨7,5,1⟩ ⟨5,1,1⟩ plan2089 0 0 = true := by decide +kernel
theorem block2117_0_0 : evaluate ⟨7,5,1⟩ ⟨3,4,1⟩ plan2117 0 0 = true := by decide +kernel
theorem block2118_0_0 : evaluate ⟨7,5,1⟩ ⟨6,2,1⟩ plan2118 0 0 = true := by decide +kernel
theorem block2387_0_0 : evaluate ⟨7,5,1⟩ ⟨7,2,1⟩ plan2387 0 0 = true := by decide +kernel
theorem block2422_0_0 : evaluate ⟨7,5,1⟩ ⟨3,5,1⟩ plan2422 0 0 = true := by decide +kernel
theorem block2429_0_0 : evaluate ⟨7,5,1⟩ ⟨6,1,1⟩ plan2429 0 0 = true := by decide +kernel
theorem block2596_0_0 : evaluate ⟨7,5,1⟩ ⟨7,1,1⟩ plan2596 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
