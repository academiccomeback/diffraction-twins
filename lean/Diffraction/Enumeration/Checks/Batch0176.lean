import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1131_1_1 : evaluate ⟨5,4,3⟩ ⟨4,3,2⟩ plan1131 1 1 = true := by decide +kernel
theorem block1359_2_0 : evaluate ⟨5,4,3⟩ ⟨3,3,2⟩ plan1359 2 0 = true := by decide +kernel
theorem block1359_2_1 : evaluate ⟨5,4,3⟩ ⟨3,3,2⟩ plan1359 2 1 = true := by decide +kernel
theorem block1359_2_2 : evaluate ⟨5,4,3⟩ ⟨3,3,2⟩ plan1359 2 2 = true := by decide +kernel
theorem block1359_2_3 : evaluate ⟨5,4,3⟩ ⟨3,3,2⟩ plan1359 2 3 = true := by decide +kernel
theorem block1360_2_0 : evaluate ⟨5,4,3⟩ ⟨4,2,2⟩ plan1360 2 0 = true := by decide +kernel
theorem block1360_2_1 : evaluate ⟨5,4,3⟩ ⟨4,2,2⟩ plan1360 2 1 = true := by decide +kernel
theorem block1360_2_2 : evaluate ⟨5,4,3⟩ ⟨4,2,2⟩ plan1360 2 2 = true := by decide +kernel
theorem block1360_2_3 : evaluate ⟨5,4,3⟩ ⟨4,2,2⟩ plan1360 2 3 = true := by decide +kernel
theorem block1482_0_0 : evaluate ⟨5,4,3⟩ ⟨3,3,3⟩ plan1482 0 0 = true := by decide +kernel
theorem block1497_0_0 : evaluate ⟨5,4,3⟩ ⟨4,2,3⟩ plan1497 0 0 = true := by decide +kernel
theorem block1520_0_0 : evaluate ⟨5,4,3⟩ ⟨3,3,1⟩ plan1520 0 0 = true := by decide +kernel
theorem block1521_0_0 : evaluate ⟨5,4,3⟩ ⟨4,2,1⟩ plan1521 0 0 = true := by decide +kernel
theorem block1751_0_0 : evaluate ⟨5,4,3⟩ ⟨3,4,2⟩ plan1751 0 0 = true := by decide +kernel
theorem block1769_0_0 : evaluate ⟨5,4,3⟩ ⟨4,1,2⟩ plan1769 0 0 = true := by decide +kernel
theorem block1770_0_0 : evaluate ⟨5,4,3⟩ ⟨5,2,2⟩ plan1770 0 0 = true := by decide +kernel
theorem block1826_0_0 : evaluate ⟨5,4,3⟩ ⟨3,2,3⟩ plan1826 0 0 = true := by decide +kernel
theorem block1840_0_0 : evaluate ⟨5,4,3⟩ ⟨4,3,1⟩ plan1840 0 0 = true := by decide +kernel
theorem block2188_0_0 : evaluate ⟨5,4,3⟩ ⟨4,4,1⟩ plan2188 0 0 = true := by decide +kernel
theorem block2204_0_0 : evaluate ⟨5,4,3⟩ ⟨3,1,3⟩ plan2204 0 0 = true := by decide +kernel
theorem block2205_0_0 : evaluate ⟨5,4,3⟩ ⟨5,3,1⟩ plan2205 0 0 = true := by decide +kernel
theorem block2253_0_0 : evaluate ⟨5,4,3⟩ ⟨3,4,1⟩ plan2253 0 0 = true := by decide +kernel
theorem block2254_0_0 : evaluate ⟨5,4,3⟩ ⟨4,1,3⟩ plan2254 0 0 = true := by decide +kernel
theorem block2255_0_0 : evaluate ⟨5,4,3⟩ ⟨5,2,1⟩ plan2255 0 0 = true := by decide +kernel
theorem block2337_0_0 : evaluate ⟨5,4,3⟩ ⟨5,1,2⟩ plan2337 0 0 = true := by decide +kernel
theorem block2390_0_0 : evaluate ⟨5,4,3⟩ ⟨5,1,1⟩ plan2390 0 0 = true := by decide +kernel
theorem block2391_0_0 : evaluate ⟨5,4,3⟩ ⟨5,1,3⟩ plan2391 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
