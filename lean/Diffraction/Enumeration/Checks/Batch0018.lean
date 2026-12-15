import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 7, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1638_0_0 : evaluate ⟨5,7,1⟩ ⟨3,2,1⟩ plan1638 0 0 = true := by decide +kernel
theorem block1639_0_0 : evaluate ⟨5,7,1⟩ ⟨4,6,1⟩ plan1639 0 0 = true := by decide +kernel
theorem block1803_0_0 : evaluate ⟨5,7,1⟩ ⟨3,3,1⟩ plan1803 0 0 = true := by decide +kernel
theorem block1804_0_0 : evaluate ⟨5,7,1⟩ ⟨4,5,1⟩ plan1804 0 0 = true := by decide +kernel
theorem block1900_0_0 : evaluate ⟨5,7,1⟩ ⟨3,4,1⟩ plan1900 0 0 = true := by decide +kernel
theorem block1901_0_0 : evaluate ⟨5,7,1⟩ ⟨4,4,1⟩ plan1901 0 0 = true := by decide +kernel
theorem block2018_0_0 : evaluate ⟨5,7,1⟩ ⟨5,4,1⟩ plan2018 0 0 = true := by decide +kernel
theorem block2041_0_0 : evaluate ⟨5,7,1⟩ ⟨3,5,1⟩ plan2041 0 0 = true := by decide +kernel
theorem block2042_0_0 : evaluate ⟨5,7,1⟩ ⟨4,3,1⟩ plan2042 0 0 = true := by decide +kernel
theorem block2106_0_0 : evaluate ⟨5,7,1⟩ ⟨3,6,1⟩ plan2106 0 0 = true := by decide +kernel
theorem block2107_0_0 : evaluate ⟨5,7,1⟩ ⟨4,2,1⟩ plan2107 0 0 = true := by decide +kernel
theorem block2269_0_0 : evaluate ⟨5,7,1⟩ ⟨5,3,1⟩ plan2269 0 0 = true := by decide +kernel
theorem block2282_0_0 : evaluate ⟨5,7,1⟩ ⟨4,1,1⟩ plan2282 0 0 = true := by decide +kernel
theorem block2486_0_0 : evaluate ⟨5,7,1⟩ ⟨5,2,1⟩ plan2486 0 0 = true := by decide +kernel
theorem block2599_0_0 : evaluate ⟨5,7,1⟩ ⟨5,1,1⟩ plan2599 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
