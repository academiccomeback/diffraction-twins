import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (12, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0037_5_25 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 5 25 = true := by decide +kernel
theorem block0037_5_26 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 5 26 = true := by decide +kernel
theorem block0037_8_216 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 8 216 = true := by decide +kernel
theorem block0037_8_217 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 8 217 = true := by decide +kernel
theorem block0037_7_109 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 7 109 = true := by decide +kernel
theorem block0037_7_110 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 7 110 = true := by decide +kernel
theorem block0037_7_111 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 7 111 = true := by decide +kernel
theorem block0037_5_28 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 5 28 = true := by decide +kernel
theorem block0037_8_232 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 8 232 = true := by decide +kernel
theorem block0037_8_233 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 8 233 = true := by decide +kernel
theorem block0037_7_117 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 7 117 = true := by decide +kernel
theorem block0037_7_118 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 7 118 = true := by decide +kernel
theorem block0037_7_119 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 7 119 = true := by decide +kernel
theorem block0037_4_15 : evaluate ⟨12,3,2⟩ ⟨6,1,1⟩ plan0037 4 15 = true := by decide +kernel
theorem block0054_0_0 : evaluate ⟨12,3,2⟩ ⟨11,2,2⟩ plan0054 0 0 = true := by decide +kernel
theorem block0057_1_0 : evaluate ⟨12,3,2⟩ ⟨3,2,1⟩ plan0057 1 0 = true := by decide +kernel
theorem block0057_2_2 : evaluate ⟨12,3,2⟩ ⟨3,2,1⟩ plan0057 2 2 = true := by decide +kernel
theorem block0057_2_3 : evaluate ⟨12,3,2⟩ ⟨3,2,1⟩ plan0057 2 3 = true := by decide +kernel
theorem block0076_0_0 : evaluate ⟨12,3,2⟩ ⟨10,2,2⟩ plan0076 0 0 = true := by decide +kernel
theorem block0078_2_0 : evaluate ⟨12,3,2⟩ ⟨4,2,1⟩ plan0078 2 0 = true := by decide +kernel
theorem block0078_2_1 : evaluate ⟨12,3,2⟩ ⟨4,2,1⟩ plan0078 2 1 = true := by decide +kernel
theorem block0078_3_4 : evaluate ⟨12,3,2⟩ ⟨4,2,1⟩ plan0078 3 4 = true := by decide +kernel
theorem block0078_3_5 : evaluate ⟨12,3,2⟩ ⟨4,2,1⟩ plan0078 3 5 = true := by decide +kernel

end Diffraction.Enumeration.Checks
