import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 12, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0601_0_0 : evaluate ⟨4,12,1⟩ ⟨4,9,1⟩ plan0601 0 0 = true := by decide +kernel
theorem block0811_0_0 : evaluate ⟨4,12,1⟩ ⟨4,8,1⟩ plan0811 0 0 = true := by decide +kernel
theorem block1097_0_0 : evaluate ⟨4,12,1⟩ ⟨4,7,1⟩ plan1097 0 0 = true := by decide +kernel
theorem block1120_0_0 : evaluate ⟨4,12,1⟩ ⟨3,2,1⟩ plan1120 0 0 = true := by decide +kernel
theorem block1121_0_0 : evaluate ⟨4,12,1⟩ ⟨3,3,1⟩ plan1121 0 0 = true := by decide +kernel
theorem block1122_0_0 : evaluate ⟨4,12,1⟩ ⟨3,4,1⟩ plan1122 0 0 = true := by decide +kernel
theorem block1123_0_0 : evaluate ⟨4,12,1⟩ ⟨3,5,1⟩ plan1123 0 0 = true := by decide +kernel
theorem block1124_1_0 : evaluate ⟨4,12,1⟩ ⟨3,6,1⟩ plan1124 1 0 = true := by decide +kernel
theorem block1124_1_1 : evaluate ⟨4,12,1⟩ ⟨3,6,1⟩ plan1124 1 1 = true := by decide +kernel
theorem block1125_1_0 : evaluate ⟨4,12,1⟩ ⟨3,7,1⟩ plan1125 1 0 = true := by decide +kernel
theorem block1125_2_2 : evaluate ⟨4,12,1⟩ ⟨3,7,1⟩ plan1125 2 2 = true := by decide +kernel
theorem block1125_2_3 : evaluate ⟨4,12,1⟩ ⟨3,7,1⟩ plan1125 2 3 = true := by decide +kernel
theorem block1126_0_0 : evaluate ⟨4,12,1⟩ ⟨3,8,1⟩ plan1126 0 0 = true := by decide +kernel
theorem block1127_0_0 : evaluate ⟨4,12,1⟩ ⟨3,9,1⟩ plan1127 0 0 = true := by decide +kernel
theorem block1128_0_0 : evaluate ⟨4,12,1⟩ ⟨3,10,1⟩ plan1128 0 0 = true := by decide +kernel
theorem block1129_0_0 : evaluate ⟨4,12,1⟩ ⟨3,11,1⟩ plan1129 0 0 = true := by decide +kernel
theorem block1314_0_0 : evaluate ⟨4,12,1⟩ ⟨4,6,1⟩ plan1314 0 0 = true := by decide +kernel
theorem block1598_0_0 : evaluate ⟨4,12,1⟩ ⟨4,5,1⟩ plan1598 0 0 = true := by decide +kernel
theorem block1839_0_0 : evaluate ⟨4,12,1⟩ ⟨4,4,1⟩ plan1839 0 0 = true := by decide +kernel
theorem block2054_0_0 : evaluate ⟨4,12,1⟩ ⟨4,3,1⟩ plan2054 0 0 = true := by decide +kernel
theorem block2242_0_0 : evaluate ⟨4,12,1⟩ ⟨4,2,1⟩ plan2242 0 0 = true := by decide +kernel
theorem block2443_0_0 : evaluate ⟨4,12,1⟩ ⟨4,1,1⟩ plan2443 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
