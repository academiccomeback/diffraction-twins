import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0847_0_0 : evaluate ⟨5,9,1⟩ ⟨3,2,1⟩ plan0847 0 0 = true := by decide +kernel
theorem block0848_0_0 : evaluate ⟨5,9,1⟩ ⟨4,8,1⟩ plan0848 0 0 = true := by decide +kernel
theorem block1014_0_0 : evaluate ⟨5,9,1⟩ ⟨5,6,1⟩ plan1014 0 0 = true := by decide +kernel
theorem block1040_0_0 : evaluate ⟨5,9,1⟩ ⟨3,3,1⟩ plan1040 0 0 = true := by decide +kernel
theorem block1041_0_0 : evaluate ⟨5,9,1⟩ ⟨4,7,1⟩ plan1041 0 0 = true := by decide +kernel
theorem block1132_1_0 : evaluate ⟨5,9,1⟩ ⟨3,4,1⟩ plan1132 1 0 = true := by decide +kernel
theorem block1132_1_1 : evaluate ⟨5,9,1⟩ ⟨3,4,1⟩ plan1132 1 1 = true := by decide +kernel
theorem block1133_1_0 : evaluate ⟨5,9,1⟩ ⟨4,6,1⟩ plan1133 1 0 = true := by decide +kernel
theorem block1133_1_1 : evaluate ⟨5,9,1⟩ ⟨4,6,1⟩ plan1133 1 1 = true := by decide +kernel
theorem block1280_2_0 : evaluate ⟨5,9,1⟩ ⟨3,5,1⟩ plan1280 2 0 = true := by decide +kernel
theorem block1280_2_1 : evaluate ⟨5,9,1⟩ ⟨3,5,1⟩ plan1280 2 1 = true := by decide +kernel
theorem block1280_2_2 : evaluate ⟨5,9,1⟩ ⟨3,5,1⟩ plan1280 2 2 = true := by decide +kernel
theorem block1280_2_3 : evaluate ⟨5,9,1⟩ ⟨3,5,1⟩ plan1280 2 3 = true := by decide +kernel
theorem block1281_1_0 : evaluate ⟨5,9,1⟩ ⟨4,5,1⟩ plan1281 1 0 = true := by decide +kernel
theorem block1281_1_1 : evaluate ⟨5,9,1⟩ ⟨4,5,1⟩ plan1281 1 1 = true := by decide +kernel
theorem block1328_0_0 : evaluate ⟨5,9,1⟩ ⟨5,5,1⟩ plan1328 0 0 = true := by decide +kernel
theorem block1363_0_0 : evaluate ⟨5,9,1⟩ ⟨3,6,1⟩ plan1363 0 0 = true := by decide +kernel
theorem block1364_0_0 : evaluate ⟨5,9,1⟩ ⟨4,4,1⟩ plan1364 0 0 = true := by decide +kernel
theorem block1570_0_0 : evaluate ⟨5,9,1⟩ ⟨3,7,1⟩ plan1570 0 0 = true := by decide +kernel
theorem block1571_0_0 : evaluate ⟨5,9,1⟩ ⟨4,3,1⟩ plan1571 0 0 = true := by decide +kernel
theorem block1642_0_0 : evaluate ⟨5,9,1⟩ ⟨3,8,1⟩ plan1642 0 0 = true := by decide +kernel
theorem block1643_0_0 : evaluate ⟨5,9,1⟩ ⟨4,2,1⟩ plan1643 0 0 = true := by decide +kernel
theorem block1772_0_0 : evaluate ⟨5,9,1⟩ ⟨5,4,1⟩ plan1772 0 0 = true := by decide +kernel
theorem block1885_0_0 : evaluate ⟨5,9,1⟩ ⟨4,1,1⟩ plan1885 0 0 = true := by decide +kernel
theorem block2067_0_0 : evaluate ⟨5,9,1⟩ ⟨5,3,1⟩ plan2067 0 0 = true := by decide +kernel
theorem block2339_0_0 : evaluate ⟨5,9,1⟩ ⟨5,2,1⟩ plan2339 0 0 = true := by decide +kernel
theorem block2538_0_0 : evaluate ⟨5,9,1⟩ ⟨5,1,1⟩ plan2538 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
