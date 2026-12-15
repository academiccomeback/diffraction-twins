import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0632_4_8 : evaluate ⟨6,9,1⟩ ⟨4,7,1⟩ plan0632 4 8 = true := by decide +kernel
theorem block0632_4_9 : evaluate ⟨6,9,1⟩ ⟨4,7,1⟩ plan0632 4 9 = true := by decide +kernel
theorem block0632_4_10 : evaluate ⟨6,9,1⟩ ⟨4,7,1⟩ plan0632 4 10 = true := by decide +kernel
theorem block0632_4_11 : evaluate ⟨6,9,1⟩ ⟨4,7,1⟩ plan0632 4 11 = true := by decide +kernel
theorem block0632_4_12 : evaluate ⟨6,9,1⟩ ⟨4,7,1⟩ plan0632 4 12 = true := by decide +kernel
theorem block0632_4_13 : evaluate ⟨6,9,1⟩ ⟨4,7,1⟩ plan0632 4 13 = true := by decide +kernel
theorem block0632_4_14 : evaluate ⟨6,9,1⟩ ⟨4,7,1⟩ plan0632 4 14 = true := by decide +kernel
theorem block0632_4_15 : evaluate ⟨6,9,1⟩ ⟨4,7,1⟩ plan0632 4 15 = true := by decide +kernel
theorem block0633_1_0 : evaluate ⟨6,9,1⟩ ⟨4,8,1⟩ plan0633 1 0 = true := by decide +kernel
theorem block0633_2_2 : evaluate ⟨6,9,1⟩ ⟨4,8,1⟩ plan0633 2 2 = true := by decide +kernel
theorem block0633_3_6 : evaluate ⟨6,9,1⟩ ⟨4,8,1⟩ plan0633 3 6 = true := by decide +kernel
theorem block0633_3_7 : evaluate ⟨6,9,1⟩ ⟨4,8,1⟩ plan0633 3 7 = true := by decide +kernel
theorem block0634_2_0 : evaluate ⟨6,9,1⟩ ⟨5,5,1⟩ plan0634 2 0 = true := by decide +kernel
theorem block0634_4_4 : evaluate ⟨6,9,1⟩ ⟨5,5,1⟩ plan0634 4 4 = true := by decide +kernel
theorem block0634_8_80 : evaluate ⟨6,9,1⟩ ⟨5,5,1⟩ plan0634 8 80 = true := by decide +kernel
theorem block0634_8_81 : evaluate ⟨6,9,1⟩ ⟨5,5,1⟩ plan0634 8 81 = true := by decide +kernel
theorem block0634_7_41 : evaluate ⟨6,9,1⟩ ⟨5,5,1⟩ plan0634 7 41 = true := by decide +kernel
theorem block0634_7_42 : evaluate ⟨6,9,1⟩ ⟨5,5,1⟩ plan0634 7 42 = true := by decide +kernel
theorem block0634_7_43 : evaluate ⟨6,9,1⟩ ⟨5,5,1⟩ plan0634 7 43 = true := by decide +kernel
theorem block0634_7_44 : evaluate ⟨6,9,1⟩ ⟨5,5,1⟩ plan0634 7 44 = true := by decide +kernel
theorem block0634_7_45 : evaluate ⟨6,9,1⟩ ⟨5,5,1⟩ plan0634 7 45 = true := by decide +kernel
theorem block0634_6_23 : evaluate ⟨6,9,1⟩ ⟨5,5,1⟩ plan0634 6 23 = true := by decide +kernel
theorem block0634_8_96 : evaluate ⟨6,9,1⟩ ⟨5,5,1⟩ plan0634 8 96 = true := by decide +kernel
theorem block0634_8_97 : evaluate ⟨6,9,1⟩ ⟨5,5,1⟩ plan0634 8 97 = true := by decide +kernel

end Diffraction.Enumeration.Checks
