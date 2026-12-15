import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 4, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1623_0_0 : evaluate ⟨8,4,1⟩ ⟨4,1,1⟩ plan1623 0 0 = true := by decide +kernel
theorem block1654_0_0 : evaluate ⟨8,4,1⟩ ⟨3,2,1⟩ plan1654 0 0 = true := by decide +kernel
theorem block1655_0_0 : evaluate ⟨8,4,1⟩ ⟨7,3,1⟩ plan1655 0 0 = true := by decide +kernel
theorem block1815_0_0 : evaluate ⟨8,4,1⟩ ⟨4,2,1⟩ plan1815 0 0 = true := by decide +kernel
theorem block1816_0_0 : evaluate ⟨8,4,1⟩ ⟨6,3,1⟩ plan1816 0 0 = true := by decide +kernel
theorem block1914_0_0 : evaluate ⟨8,4,1⟩ ⟨5,2,1⟩ plan1914 0 0 = true := by decide +kernel
theorem block1915_0_0 : evaluate ⟨8,4,1⟩ ⟨5,3,1⟩ plan1915 0 0 = true := by decide +kernel
theorem block2013_0_0 : evaluate ⟨8,4,1⟩ ⟨5,4,1⟩ plan2013 0 0 = true := by decide +kernel
theorem block2025_0_0 : evaluate ⟨8,4,1⟩ ⟨5,1,1⟩ plan2025 0 0 = true := by decide +kernel
theorem block2045_0_0 : evaluate ⟨8,4,1⟩ ⟨4,3,1⟩ plan2045 0 0 = true := by decide +kernel
theorem block2046_0_0 : evaluate ⟨8,4,1⟩ ⟨6,2,1⟩ plan2046 0 0 = true := by decide +kernel
theorem block2119_0_0 : evaluate ⟨8,4,1⟩ ⟨3,3,1⟩ plan2119 0 0 = true := by decide +kernel
theorem block2120_0_0 : evaluate ⟨8,4,1⟩ ⟨7,2,1⟩ plan2120 0 0 = true := by decide +kernel
theorem block2266_0_0 : evaluate ⟨8,4,1⟩ ⟨4,4,1⟩ plan2266 0 0 = true := by decide +kernel
theorem block2273_0_0 : evaluate ⟨8,4,1⟩ ⟨6,1,1⟩ plan2273 0 0 = true := by decide +kernel
theorem block2478_0_0 : evaluate ⟨8,4,1⟩ ⟨3,4,1⟩ plan2478 0 0 = true := by decide +kernel
theorem block2489_0_0 : evaluate ⟨8,4,1⟩ ⟨7,1,1⟩ plan2489 0 0 = true := by decide +kernel
theorem block2601_0_0 : evaluate ⟨8,4,1⟩ ⟨8,1,1⟩ plan2601 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
