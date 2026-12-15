import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 7, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0942_3_5 : evaluate ⟨5,7,2⟩ ⟨3,5,1⟩ plan0942 3 5 = true := by decide +kernel
theorem block0942_3_6 : evaluate ⟨5,7,2⟩ ⟨3,5,1⟩ plan0942 3 6 = true := by decide +kernel
theorem block0942_3_7 : evaluate ⟨5,7,2⟩ ⟨3,5,1⟩ plan0942 3 7 = true := by decide +kernel
theorem block1013_0_0 : evaluate ⟨5,7,2⟩ ⟨5,6,1⟩ plan1013 0 0 = true := by decide +kernel
theorem block1070_2_0 : evaluate ⟨5,7,2⟩ ⟨3,3,2⟩ plan1070 2 0 = true := by decide +kernel
theorem block1070_3_2 : evaluate ⟨5,7,2⟩ ⟨3,3,2⟩ plan1070 3 2 = true := by decide +kernel
theorem block1070_3_3 : evaluate ⟨5,7,2⟩ ⟨3,3,2⟩ plan1070 3 3 = true := by decide +kernel
theorem block1070_3_4 : evaluate ⟨5,7,2⟩ ⟨3,3,2⟩ plan1070 3 4 = true := by decide +kernel
theorem block1070_3_5 : evaluate ⟨5,7,2⟩ ⟨3,3,2⟩ plan1070 3 5 = true := by decide +kernel
theorem block1070_3_6 : evaluate ⟨5,7,2⟩ ⟨3,3,2⟩ plan1070 3 6 = true := by decide +kernel
theorem block1070_3_7 : evaluate ⟨5,7,2⟩ ⟨3,3,2⟩ plan1070 3 7 = true := by decide +kernel
theorem block1074_4_0 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 0 = true := by decide +kernel
theorem block1074_4_1 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 1 = true := by decide +kernel
theorem block1074_4_2 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 2 = true := by decide +kernel
theorem block1074_4_3 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 3 = true := by decide +kernel
theorem block1074_4_4 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 4 = true := by decide +kernel
theorem block1074_4_5 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 5 = true := by decide +kernel
theorem block1074_4_6 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 6 = true := by decide +kernel
theorem block1074_4_7 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 7 = true := by decide +kernel
theorem block1074_4_8 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 8 = true := by decide +kernel
theorem block1074_4_9 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 9 = true := by decide +kernel

end Diffraction.Enumeration.Checks
