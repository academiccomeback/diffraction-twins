import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 7, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1052_4_11 : evaluate ⟨7,7,1⟩ ⟨4,5,1⟩ plan1052 4 11 = true := by decide +kernel
theorem block1052_4_12 : evaluate ⟨7,7,1⟩ ⟨4,5,1⟩ plan1052 4 12 = true := by decide +kernel
theorem block1052_4_13 : evaluate ⟨7,7,1⟩ ⟨4,5,1⟩ plan1052 4 13 = true := by decide +kernel
theorem block1052_4_14 : evaluate ⟨7,7,1⟩ ⟨4,5,1⟩ plan1052 4 14 = true := by decide +kernel
theorem block1052_4_15 : evaluate ⟨7,7,1⟩ ⟨4,5,1⟩ plan1052 4 15 = true := by decide +kernel
theorem block1053_2_0 : evaluate ⟨7,7,1⟩ ⟨5,3,1⟩ plan1053 2 0 = true := by decide +kernel
theorem block1053_3_2 : evaluate ⟨7,7,1⟩ ⟨5,3,1⟩ plan1053 3 2 = true := by decide +kernel
theorem block1053_3_3 : evaluate ⟨7,7,1⟩ ⟨5,3,1⟩ plan1053 3 3 = true := by decide +kernel
theorem block1053_3_4 : evaluate ⟨7,7,1⟩ ⟨5,3,1⟩ plan1053 3 4 = true := by decide +kernel
theorem block1053_3_5 : evaluate ⟨7,7,1⟩ ⟨5,3,1⟩ plan1053 3 5 = true := by decide +kernel
theorem block1053_3_6 : evaluate ⟨7,7,1⟩ ⟨5,3,1⟩ plan1053 3 6 = true := by decide +kernel
theorem block1053_3_7 : evaluate ⟨7,7,1⟩ ⟨5,3,1⟩ plan1053 3 7 = true := by decide +kernel
theorem block1148_0_0 : evaluate ⟨7,7,1⟩ ⟨4,6,1⟩ plan1148 0 0 = true := by decide +kernel
theorem block1149_2_0 : evaluate ⟨7,7,1⟩ ⟨5,2,1⟩ plan1149 2 0 = true := by decide +kernel
theorem block1149_2_1 : evaluate ⟨7,7,1⟩ ⟨5,2,1⟩ plan1149 2 1 = true := by decide +kernel
theorem block1149_2_2 : evaluate ⟨7,7,1⟩ ⟨5,2,1⟩ plan1149 2 2 = true := by decide +kernel
theorem block1149_2_3 : evaluate ⟨7,7,1⟩ ⟨5,2,1⟩ plan1149 2 3 = true := by decide +kernel
theorem block1286_0_0 : evaluate ⟨7,7,1⟩ ⟨3,5,1⟩ plan1286 0 0 = true := by decide +kernel
theorem block1287_0_0 : evaluate ⟨7,7,1⟩ ⟨6,3,1⟩ plan1287 0 0 = true := by decide +kernel
theorem block1337_0_0 : evaluate ⟨7,7,1⟩ ⟨4,7,1⟩ plan1337 0 0 = true := by decide +kernel
theorem block1341_0_0 : evaluate ⟨7,7,1⟩ ⟨5,1,1⟩ plan1341 0 0 = true := by decide +kernel
theorem block1620_0_0 : evaluate ⟨7,7,1⟩ ⟨7,3,1⟩ plan1620 0 0 = true := by decide +kernel
theorem block1652_0_0 : evaluate ⟨7,7,1⟩ ⟨3,6,1⟩ plan1652 0 0 = true := by decide +kernel
theorem block1653_0_0 : evaluate ⟨7,7,1⟩ ⟨6,2,1⟩ plan1653 0 0 = true := by decide +kernel
theorem block2083_0_0 : evaluate ⟨7,7,1⟩ ⟨3,7,1⟩ plan2083 0 0 = true := by decide +kernel
theorem block2090_0_0 : evaluate ⟨7,7,1⟩ ⟨6,1,1⟩ plan2090 0 0 = true := by decide +kernel
theorem block2221_0_0 : evaluate ⟨7,7,1⟩ ⟨7,2,1⟩ plan2221 0 0 = true := by decide +kernel
theorem block2528_0_0 : evaluate ⟨7,7,1⟩ ⟨7,1,1⟩ plan2528 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
