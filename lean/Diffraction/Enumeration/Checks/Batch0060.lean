import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 10, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1042_4_11 : evaluate ⟨5,10,1⟩ ⟨3,6,1⟩ plan1042 4 11 = true := by decide +kernel
theorem block1042_3_6 : evaluate ⟨5,10,1⟩ ⟨3,6,1⟩ plan1042 3 6 = true := by decide +kernel
theorem block1042_4_14 : evaluate ⟨5,10,1⟩ ⟨3,6,1⟩ plan1042 4 14 = true := by decide +kernel
theorem block1042_4_15 : evaluate ⟨5,10,1⟩ ⟨3,6,1⟩ plan1042 4 15 = true := by decide +kernel
theorem block1043_2_0 : evaluate ⟨5,10,1⟩ ⟨4,5,1⟩ plan1043 2 0 = true := by decide +kernel
theorem block1043_3_2 : evaluate ⟨5,10,1⟩ ⟨4,5,1⟩ plan1043 3 2 = true := by decide +kernel
theorem block1043_5_12 : evaluate ⟨5,10,1⟩ ⟨4,5,1⟩ plan1043 5 12 = true := by decide +kernel
theorem block1043_5_13 : evaluate ⟨5,10,1⟩ ⟨4,5,1⟩ plan1043 5 13 = true := by decide +kernel
theorem block1043_4_7 : evaluate ⟨5,10,1⟩ ⟨4,5,1⟩ plan1043 4 7 = true := by decide +kernel
theorem block1043_4_8 : evaluate ⟨5,10,1⟩ ⟨4,5,1⟩ plan1043 4 8 = true := by decide +kernel
theorem block1043_5_18 : evaluate ⟨5,10,1⟩ ⟨4,5,1⟩ plan1043 5 18 = true := by decide +kernel
theorem block1043_5_19 : evaluate ⟨5,10,1⟩ ⟨4,5,1⟩ plan1043 5 19 = true := by decide +kernel
theorem block1043_4_10 : evaluate ⟨5,10,1⟩ ⟨4,5,1⟩ plan1043 4 10 = true := by decide +kernel
theorem block1043_4_11 : evaluate ⟨5,10,1⟩ ⟨4,5,1⟩ plan1043 4 11 = true := by decide +kernel
theorem block1043_2_3 : evaluate ⟨5,10,1⟩ ⟨4,5,1⟩ plan1043 2 3 = true := by decide +kernel
theorem block1134_1_0 : evaluate ⟨5,10,1⟩ ⟨3,7,1⟩ plan1134 1 0 = true := by decide +kernel
theorem block1134_2_2 : evaluate ⟨5,10,1⟩ ⟨3,7,1⟩ plan1134 2 2 = true := by decide +kernel
theorem block1134_2_3 : evaluate ⟨5,10,1⟩ ⟨3,7,1⟩ plan1134 2 3 = true := by decide +kernel
theorem block1135_0_0 : evaluate ⟨5,10,1⟩ ⟨4,4,1⟩ plan1135 0 0 = true := by decide +kernel
theorem block1265_0_0 : evaluate ⟨5,10,1⟩ ⟨5,5,1⟩ plan1265 0 0 = true := by decide +kernel
theorem block1282_0_0 : evaluate ⟨5,10,1⟩ ⟨3,8,1⟩ plan1282 0 0 = true := by decide +kernel
theorem block1283_0_0 : evaluate ⟨5,10,1⟩ ⟨4,3,1⟩ plan1283 0 0 = true := by decide +kernel
theorem block1365_0_0 : evaluate ⟨5,10,1⟩ ⟨3,9,1⟩ plan1365 0 0 = true := by decide +kernel
theorem block1366_0_0 : evaluate ⟨5,10,1⟩ ⟨4,2,1⟩ plan1366 0 0 = true := by decide +kernel
theorem block1607_0_0 : evaluate ⟨5,10,1⟩ ⟨5,4,1⟩ plan1607 0 0 = true := by decide +kernel
theorem block1629_0_0 : evaluate ⟨5,10,1⟩ ⟨4,1,1⟩ plan1629 0 0 = true := by decide +kernel
theorem block1996_0_0 : evaluate ⟨5,10,1⟩ ⟨5,3,1⟩ plan1996 0 0 = true := by decide +kernel
theorem block2256_0_0 : evaluate ⟨5,10,1⟩ ⟨5,2,1⟩ plan2256 0 0 = true := by decide +kernel
theorem block2506_0_0 : evaluate ⟨5,10,1⟩ ⟨5,1,1⟩ plan2506 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
