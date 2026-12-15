import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 7, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1074_4_10 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 10 = true := by decide +kernel
theorem block1074_4_11 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 11 = true := by decide +kernel
theorem block1074_4_12 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 12 = true := by decide +kernel
theorem block1074_4_13 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 4 13 = true := by decide +kernel
theorem block1074_3_7 : evaluate ⟨5,7,2⟩ ⟨4,5,1⟩ plan1074 3 7 = true := by decide +kernel
theorem block1176_3_0 : evaluate ⟨5,7,2⟩ ⟨3,2,2⟩ plan1176 3 0 = true := by decide +kernel
theorem block1176_4_2 : evaluate ⟨5,7,2⟩ ⟨3,2,2⟩ plan1176 4 2 = true := by decide +kernel
theorem block1176_4_3 : evaluate ⟨5,7,2⟩ ⟨3,2,2⟩ plan1176 4 3 = true := by decide +kernel
theorem block1176_3_2 : evaluate ⟨5,7,2⟩ ⟨3,2,2⟩ plan1176 3 2 = true := by decide +kernel
theorem block1176_4_6 : evaluate ⟨5,7,2⟩ ⟨3,2,2⟩ plan1176 4 6 = true := by decide +kernel
theorem block1176_4_7 : evaluate ⟨5,7,2⟩ ⟨3,2,2⟩ plan1176 4 7 = true := by decide +kernel
theorem block1176_4_8 : evaluate ⟨5,7,2⟩ ⟨3,2,2⟩ plan1176 4 8 = true := by decide +kernel
theorem block1176_4_9 : evaluate ⟨5,7,2⟩ ⟨3,2,2⟩ plan1176 4 9 = true := by decide +kernel
theorem block1176_3_5 : evaluate ⟨5,7,2⟩ ⟨3,2,2⟩ plan1176 3 5 = true := by decide +kernel
theorem block1176_4_12 : evaluate ⟨5,7,2⟩ ⟨3,2,2⟩ plan1176 4 12 = true := by decide +kernel
theorem block1176_4_13 : evaluate ⟨5,7,2⟩ ⟨3,2,2⟩ plan1176 4 13 = true := by decide +kernel
theorem block1176_4_14 : evaluate ⟨5,7,2⟩ ⟨3,2,2⟩ plan1176 4 14 = true := by decide +kernel
theorem block1176_4_15 : evaluate ⟨5,7,2⟩ ⟨3,2,2⟩ plan1176 4 15 = true := by decide +kernel
theorem block1182_4_0 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 0 = true := by decide +kernel
theorem block1182_4_1 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 1 = true := by decide +kernel
theorem block1182_4_2 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 2 = true := by decide +kernel
theorem block1182_4_3 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 3 = true := by decide +kernel
theorem block1182_4_4 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 4 = true := by decide +kernel

end Diffraction.Enumeration.Checks
