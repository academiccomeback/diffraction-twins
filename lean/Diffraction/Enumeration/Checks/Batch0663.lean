import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (18, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0432_2_2 : evaluate ⟨18,2,2⟩ ⟨6,2,2⟩ plan0432 2 2 = true := by decide +kernel
theorem block0432_2_3 : evaluate ⟨18,2,2⟩ ⟨6,2,2⟩ plan0432 2 3 = true := by decide +kernel
theorem block0435_1_0 : evaluate ⟨18,2,2⟩ ⟨14,1,1⟩ plan0435 1 0 = true := by decide +kernel
theorem block0435_4_8 : evaluate ⟨18,2,2⟩ ⟨14,1,1⟩ plan0435 4 8 = true := by decide +kernel
theorem block0435_4_9 : evaluate ⟨18,2,2⟩ ⟨14,1,1⟩ plan0435 4 9 = true := by decide +kernel
theorem block0435_4_10 : evaluate ⟨18,2,2⟩ ⟨14,1,1⟩ plan0435 4 10 = true := by decide +kernel
theorem block0435_4_11 : evaluate ⟨18,2,2⟩ ⟨14,1,1⟩ plan0435 4 11 = true := by decide +kernel
theorem block0435_4_12 : evaluate ⟨18,2,2⟩ ⟨14,1,1⟩ plan0435 4 12 = true := by decide +kernel
theorem block0435_4_13 : evaluate ⟨18,2,2⟩ ⟨14,1,1⟩ plan0435 4 13 = true := by decide +kernel
theorem block0435_4_14 : evaluate ⟨18,2,2⟩ ⟨14,1,1⟩ plan0435 4 14 = true := by decide +kernel
theorem block0435_4_15 : evaluate ⟨18,2,2⟩ ⟨14,1,1⟩ plan0435 4 15 = true := by decide +kernel
theorem block0717_1_0 : evaluate ⟨18,2,2⟩ ⟨5,2,2⟩ plan0717 1 0 = true := by decide +kernel
theorem block0717_2_2 : evaluate ⟨18,2,2⟩ ⟨5,2,2⟩ plan0717 2 2 = true := by decide +kernel
theorem block0717_2_3 : evaluate ⟨18,2,2⟩ ⟨5,2,2⟩ plan0717 2 3 = true := by decide +kernel
theorem block0733_1_0 : evaluate ⟨18,2,2⟩ ⟨15,1,1⟩ plan0733 1 0 = true := by decide +kernel
theorem block0733_3_4 : evaluate ⟨18,2,2⟩ ⟨15,1,1⟩ plan0733 3 4 = true := by decide +kernel
theorem block0733_3_5 : evaluate ⟨18,2,2⟩ ⟨15,1,1⟩ plan0733 3 5 = true := by decide +kernel
theorem block0733_3_6 : evaluate ⟨18,2,2⟩ ⟨15,1,1⟩ plan0733 3 6 = true := by decide +kernel
theorem block0733_3_7 : evaluate ⟨18,2,2⟩ ⟨15,1,1⟩ plan0733 3 7 = true := by decide +kernel
theorem block1080_1_0 : evaluate ⟨18,2,2⟩ ⟨4,2,2⟩ plan1080 1 0 = true := by decide +kernel
theorem block1080_2_2 : evaluate ⟨18,2,2⟩ ⟨4,2,2⟩ plan1080 2 2 = true := by decide +kernel
theorem block1080_2_3 : evaluate ⟨18,2,2⟩ ⟨4,2,2⟩ plan1080 2 3 = true := by decide +kernel
theorem block1085_1_0 : evaluate ⟨18,2,2⟩ ⟨16,1,1⟩ plan1085 1 0 = true := by decide +kernel
theorem block1085_2_2 : evaluate ⟨18,2,2⟩ ⟨16,1,1⟩ plan1085 2 2 = true := by decide +kernel
theorem block1085_2_3 : evaluate ⟨18,2,2⟩ ⟨16,1,1⟩ plan1085 2 3 = true := by decide +kernel

end Diffraction.Enumeration.Checks
