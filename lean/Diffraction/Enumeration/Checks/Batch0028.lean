import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (10, 4, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0612_0_0 : evaluate ⟨10,4,1⟩ ⟨4,1,1⟩ plan0612 0 0 = true := by decide +kernel
theorem block0877_0_0 : evaluate ⟨10,4,1⟩ ⟨3,2,1⟩ plan0877 0 0 = true := by decide +kernel
theorem block0878_0_0 : evaluate ⟨10,4,1⟩ ⟨9,3,1⟩ plan0878 0 0 = true := by decide +kernel
theorem block1007_0_0 : evaluate ⟨10,4,1⟩ ⟨7,4,1⟩ plan1007 0 0 = true := by decide +kernel
theorem block1017_0_0 : evaluate ⟨10,4,1⟩ ⟨5,1,1⟩ plan1017 0 0 = true := by decide +kernel
theorem block1064_0_0 : evaluate ⟨10,4,1⟩ ⟨4,2,1⟩ plan1064 0 0 = true := by decide +kernel
theorem block1065_0_0 : evaluate ⟨10,4,1⟩ ⟨8,3,1⟩ plan1065 0 0 = true := by decide +kernel
theorem block1156_0_0 : evaluate ⟨10,4,1⟩ ⟨5,2,1⟩ plan1156 0 0 = true := by decide +kernel
theorem block1157_0_0 : evaluate ⟨10,4,1⟩ ⟨7,3,1⟩ plan1157 0 0 = true := by decide +kernel
theorem block1292_0_0 : evaluate ⟨10,4,1⟩ ⟨6,2,1⟩ plan1292 0 0 = true := by decide +kernel
theorem block1293_0_0 : evaluate ⟨10,4,1⟩ ⟨6,3,1⟩ plan1293 0 0 = true := by decide +kernel
theorem block1325_0_0 : evaluate ⟨10,4,1⟩ ⟨6,4,1⟩ plan1325 0 0 = true := by decide +kernel
theorem block1332_0_0 : evaluate ⟨10,4,1⟩ ⟨6,1,1⟩ plan1332 0 0 = true := by decide +kernel
theorem block1400_0_0 : evaluate ⟨10,4,1⟩ ⟨5,3,1⟩ plan1400 0 0 = true := by decide +kernel
theorem block1401_0_0 : evaluate ⟨10,4,1⟩ ⟨7,2,1⟩ plan1401 0 0 = true := by decide +kernel
theorem block1578_0_0 : evaluate ⟨10,4,1⟩ ⟨4,3,1⟩ plan1578 0 0 = true := by decide +kernel
theorem block1579_0_0 : evaluate ⟨10,4,1⟩ ⟨8,2,1⟩ plan1579 0 0 = true := by decide +kernel
theorem block1664_0_0 : evaluate ⟨10,4,1⟩ ⟨3,3,1⟩ plan1664 0 0 = true := by decide +kernel
theorem block1665_0_0 : evaluate ⟨10,4,1⟩ ⟨9,2,1⟩ plan1665 0 0 = true := by decide +kernel
theorem block1759_0_0 : evaluate ⟨10,4,1⟩ ⟨5,4,1⟩ plan1759 0 0 = true := by decide +kernel
theorem block1779_0_0 : evaluate ⟨10,4,1⟩ ⟨7,1,1⟩ plan1779 0 0 = true := by decide +kernel
theorem block2064_0_0 : evaluate ⟨10,4,1⟩ ⟨4,4,1⟩ plan2064 0 0 = true := by decide +kernel
theorem block2073_0_0 : evaluate ⟨10,4,1⟩ ⟨8,1,1⟩ plan2073 0 0 = true := by decide +kernel
theorem block2329_0_0 : evaluate ⟨10,4,1⟩ ⟨3,4,1⟩ plan2329 0 0 = true := by decide +kernel
theorem block2345_0_0 : evaluate ⟨10,4,1⟩ ⟨9,1,1⟩ plan2345 0 0 = true := by decide +kernel
theorem block2540_0_0 : evaluate ⟨10,4,1⟩ ⟨10,1,1⟩ plan2540 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
