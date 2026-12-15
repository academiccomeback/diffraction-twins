import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 8, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1050_2_2 : evaluate ⟨6,8,1⟩ ⟨4,6,1⟩ plan1050 2 2 = true := by decide +kernel
theorem block1050_2_3 : evaluate ⟨6,8,1⟩ ⟨4,6,1⟩ plan1050 2 3 = true := by decide +kernel
theorem block1051_0_0 : evaluate ⟨6,8,1⟩ ⟨4,7,1⟩ plan1051 0 0 = true := by decide +kernel
theorem block1115_0_0 : evaluate ⟨6,8,1⟩ ⟨4,1,1⟩ plan1115 0 0 = true := by decide +kernel
theorem block1140_3_0 : evaluate ⟨6,8,1⟩ ⟨3,5,1⟩ plan1140 3 0 = true := by decide +kernel
theorem block1140_3_1 : evaluate ⟨6,8,1⟩ ⟨3,5,1⟩ plan1140 3 1 = true := by decide +kernel
theorem block1140_3_2 : evaluate ⟨6,8,1⟩ ⟨3,5,1⟩ plan1140 3 2 = true := by decide +kernel
theorem block1140_4_6 : evaluate ⟨6,8,1⟩ ⟨3,5,1⟩ plan1140 4 6 = true := by decide +kernel
theorem block1140_4_7 : evaluate ⟨6,8,1⟩ ⟨3,5,1⟩ plan1140 4 7 = true := by decide +kernel
theorem block1140_4_8 : evaluate ⟨6,8,1⟩ ⟨3,5,1⟩ plan1140 4 8 = true := by decide +kernel
theorem block1140_4_9 : evaluate ⟨6,8,1⟩ ⟨3,5,1⟩ plan1140 4 9 = true := by decide +kernel
theorem block1140_4_10 : evaluate ⟨6,8,1⟩ ⟨3,5,1⟩ plan1140 4 10 = true := by decide +kernel
theorem block1140_4_11 : evaluate ⟨6,8,1⟩ ⟨3,5,1⟩ plan1140 4 11 = true := by decide +kernel
theorem block1140_3_6 : evaluate ⟨6,8,1⟩ ⟨3,5,1⟩ plan1140 3 6 = true := by decide +kernel
theorem block1140_4_14 : evaluate ⟨6,8,1⟩ ⟨3,5,1⟩ plan1140 4 14 = true := by decide +kernel
theorem block1140_4_15 : evaluate ⟨6,8,1⟩ ⟨3,5,1⟩ plan1140 4 15 = true := by decide +kernel
theorem block1141_2_0 : evaluate ⟨6,8,1⟩ ⟨5,4,1⟩ plan1141 2 0 = true := by decide +kernel
theorem block1141_3_2 : evaluate ⟨6,8,1⟩ ⟨5,4,1⟩ plan1141 3 2 = true := by decide +kernel
theorem block1141_3_3 : evaluate ⟨6,8,1⟩ ⟨5,4,1⟩ plan1141 3 3 = true := by decide +kernel
theorem block1141_3_4 : evaluate ⟨6,8,1⟩ ⟨5,4,1⟩ plan1141 3 4 = true := by decide +kernel
theorem block1141_3_5 : evaluate ⟨6,8,1⟩ ⟨5,4,1⟩ plan1141 3 5 = true := by decide +kernel
theorem block1141_2_3 : evaluate ⟨6,8,1⟩ ⟨5,4,1⟩ plan1141 2 3 = true := by decide +kernel
theorem block1333_0_0 : evaluate ⟨6,8,1⟩ ⟨6,4,1⟩ plan1333 0 0 = true := by decide +kernel
theorem block1379_1_0 : evaluate ⟨6,8,1⟩ ⟨3,6,1⟩ plan1379 1 0 = true := by decide +kernel
theorem block1379_1_1 : evaluate ⟨6,8,1⟩ ⟨3,6,1⟩ plan1379 1 1 = true := by decide +kernel

end Diffraction.Enumeration.Checks
