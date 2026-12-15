import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 8, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1278_0_0 : evaluate ⟨5,8,1⟩ ⟨3,2,1⟩ plan1278 0 0 = true := by decide +kernel
theorem block1279_0_0 : evaluate ⟨5,8,1⟩ ⟨4,7,1⟩ plan1279 0 0 = true := by decide +kernel
theorem block1361_0_0 : evaluate ⟨5,8,1⟩ ⟨3,3,1⟩ plan1361 0 0 = true := by decide +kernel
theorem block1362_0_0 : evaluate ⟨5,8,1⟩ ⟨4,6,1⟩ plan1362 0 0 = true := by decide +kernel
theorem block1544_0_0 : evaluate ⟨5,8,1⟩ ⟨5,5,1⟩ plan1544 0 0 = true := by decide +kernel
theorem block1568_0_0 : evaluate ⟨5,8,1⟩ ⟨3,4,1⟩ plan1568 0 0 = true := by decide +kernel
theorem block1569_0_0 : evaluate ⟨5,8,1⟩ ⟨4,5,1⟩ plan1569 0 0 = true := by decide +kernel
theorem block1640_0_0 : evaluate ⟨5,8,1⟩ ⟨3,5,1⟩ plan1640 0 0 = true := by decide +kernel
theorem block1641_0_0 : evaluate ⟨5,8,1⟩ ⟨4,4,1⟩ plan1641 0 0 = true := by decide +kernel
theorem block1805_0_0 : evaluate ⟨5,8,1⟩ ⟨3,6,1⟩ plan1805 0 0 = true := by decide +kernel
theorem block1806_0_0 : evaluate ⟨5,8,1⟩ ⟨4,3,1⟩ plan1806 0 0 = true := by decide +kernel
theorem block1869_0_0 : evaluate ⟨5,8,1⟩ ⟨5,4,1⟩ plan1869 0 0 = true := by decide +kernel
theorem block1902_0_0 : evaluate ⟨5,8,1⟩ ⟨3,7,1⟩ plan1902 0 0 = true := by decide +kernel
theorem block1903_0_0 : evaluate ⟨5,8,1⟩ ⟨4,2,1⟩ plan1903 0 0 = true := by decide +kernel
theorem block2093_0_0 : evaluate ⟨5,8,1⟩ ⟨4,1,1⟩ plan2093 0 0 = true := by decide +kernel
theorem block2208_0_0 : evaluate ⟨5,8,1⟩ ⟨5,3,1⟩ plan2208 0 0 = true := by decide +kernel
theorem block2416_0_0 : evaluate ⟨5,8,1⟩ ⟨5,2,1⟩ plan2416 0 0 = true := by decide +kernel
theorem block2585_0_0 : evaluate ⟨5,8,1⟩ ⟨5,1,1⟩ plan2585 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
