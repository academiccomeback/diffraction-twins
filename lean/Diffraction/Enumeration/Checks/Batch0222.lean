import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1178_3_7 : evaluate ⟨11,3,2⟩ ⟨3,2,2⟩ plan1178 3 7 = true := by decide +kernel
theorem block1186_4_0 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 4 0 = true := by decide +kernel
theorem block1186_4_1 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 4 1 = true := by decide +kernel
theorem block1186_3_1 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 3 1 = true := by decide +kernel
theorem block1186_4_4 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 4 4 = true := by decide +kernel
theorem block1186_4_5 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 4 5 = true := by decide +kernel
theorem block1186_4_6 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 4 6 = true := by decide +kernel
theorem block1186_4_7 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 4 7 = true := by decide +kernel
theorem block1186_4_8 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 4 8 = true := by decide +kernel
theorem block1186_4_9 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 4 9 = true := by decide +kernel
theorem block1186_4_10 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 4 10 = true := by decide +kernel
theorem block1186_4_11 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 4 11 = true := by decide +kernel
theorem block1186_5_24 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 5 24 = true := by decide +kernel
theorem block1186_5_25 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 5 25 = true := by decide +kernel
theorem block1186_5_26 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 5 26 = true := by decide +kernel
theorem block1186_5_27 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 5 27 = true := by decide +kernel
theorem block1186_5_28 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 5 28 = true := by decide +kernel
theorem block1186_5_29 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 5 29 = true := by decide +kernel
theorem block1186_5_30 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 5 30 = true := by decide +kernel
theorem block1186_5_31 : evaluate ⟨11,3,2⟩ ⟨10,2,1⟩ plan1186 5 31 = true := by decide +kernel
theorem block1198_1_0 : evaluate ⟨11,3,2⟩ ⟨5,3,1⟩ plan1198 1 0 = true := by decide +kernel
theorem block1198_2_2 : evaluate ⟨11,3,2⟩ ⟨5,3,1⟩ plan1198 2 2 = true := by decide +kernel

end Diffraction.Enumeration.Checks
