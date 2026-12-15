import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0106_2_0 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 2 0 = true := by decide +kernel
theorem block0106_3_2 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 3 2 = true := by decide +kernel
theorem block0106_4_6 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 4 6 = true := by decide +kernel
theorem block0106_6_28 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 6 28 = true := by decide +kernel
theorem block0106_6_29 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 6 29 = true := by decide +kernel
theorem block0106_5_15 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 5 15 = true := by decide +kernel
theorem block0106_3_4 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 3 4 = true := by decide +kernel
theorem block0106_4_10 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 4 10 = true := by decide +kernel
theorem block0106_7_88 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 7 88 = true := by decide +kernel
theorem block0106_7_89 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 7 89 = true := by decide +kernel
theorem block0106_6_45 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 6 45 = true := by decide +kernel
theorem block0106_5_23 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 5 23 = true := by decide +kernel
theorem block0106_4_12 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 4 12 = true := by decide +kernel
theorem block0106_7_104 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 7 104 = true := by decide +kernel
theorem block0106_7_105 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 7 105 = true := by decide +kernel
theorem block0106_6_53 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 6 53 = true := by decide +kernel
theorem block0106_5_27 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 5 27 = true := by decide +kernel
theorem block0106_6_56 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 6 56 = true := by decide +kernel
theorem block0106_6_57 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 6 57 = true := by decide +kernel
theorem block0106_5_29 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 5 29 = true := by decide +kernel
theorem block0106_4_15 : evaluate ⟨6,4,3⟩ ⟨5,3,3⟩ plan0106 4 15 = true := by decide +kernel
theorem block0113_3_0 : evaluate ⟨6,4,3⟩ ⟨3,2,1⟩ plan0113 3 0 = true := by decide +kernel
theorem block0113_4_2 : evaluate ⟨6,4,3⟩ ⟨3,2,1⟩ plan0113 4 2 = true := by decide +kernel
theorem block0113_12_768 : evaluate ⟨6,4,3⟩ ⟨3,2,1⟩ plan0113 12 768 = true := by decide +kernel
theorem block0113_12_769 : evaluate ⟨6,4,3⟩ ⟨3,2,1⟩ plan0113 12 769 = true := by decide +kernel
theorem block0113_11_385 : evaluate ⟨6,4,3⟩ ⟨3,2,1⟩ plan0113 11 385 = true := by decide +kernel
theorem block0113_10_193 : evaluate ⟨6,4,3⟩ ⟨3,2,1⟩ plan0113 10 193 = true := by decide +kernel
theorem block0113_9_97 : evaluate ⟨6,4,3⟩ ⟨3,2,1⟩ plan0113 9 97 = true := by decide +kernel
theorem block0113_9_98 : evaluate ⟨6,4,3⟩ ⟨3,2,1⟩ plan0113 9 98 = true := by decide +kernel
theorem block0113_10_198 : evaluate ⟨6,4,3⟩ ⟨3,2,1⟩ plan0113 10 198 = true := by decide +kernel

end Diffraction.Enumeration.Checks
