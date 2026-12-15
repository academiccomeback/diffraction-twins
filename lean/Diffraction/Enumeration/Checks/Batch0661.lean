import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (18, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0229_3_0 : evaluate ⟨18,2,2⟩ ⟨7,2,1⟩ plan0229 3 0 = true := by decide +kernel
theorem block0229_3_1 : evaluate ⟨18,2,2⟩ ⟨7,2,1⟩ plan0229 3 1 = true := by decide +kernel
theorem block0229_3_2 : evaluate ⟨18,2,2⟩ ⟨7,2,1⟩ plan0229 3 2 = true := by decide +kernel
theorem block0229_3_3 : evaluate ⟨18,2,2⟩ ⟨7,2,1⟩ plan0229 3 3 = true := by decide +kernel
theorem block0229_4_8 : evaluate ⟨18,2,2⟩ ⟨7,2,1⟩ plan0229 4 8 = true := by decide +kernel
theorem block0229_4_9 : evaluate ⟨18,2,2⟩ ⟨7,2,1⟩ plan0229 4 9 = true := by decide +kernel
theorem block0229_4_10 : evaluate ⟨18,2,2⟩ ⟨7,2,1⟩ plan0229 4 10 = true := by decide +kernel
theorem block0229_4_11 : evaluate ⟨18,2,2⟩ ⟨7,2,1⟩ plan0229 4 11 = true := by decide +kernel
theorem block0229_4_12 : evaluate ⟨18,2,2⟩ ⟨7,2,1⟩ plan0229 4 12 = true := by decide +kernel
theorem block0229_4_13 : evaluate ⟨18,2,2⟩ ⟨7,2,1⟩ plan0229 4 13 = true := by decide +kernel
theorem block0229_4_14 : evaluate ⟨18,2,2⟩ ⟨7,2,1⟩ plan0229 4 14 = true := by decide +kernel
theorem block0229_4_15 : evaluate ⟨18,2,2⟩ ⟨7,2,1⟩ plan0229 4 15 = true := by decide +kernel
theorem block0230_0_0 : evaluate ⟨18,2,2⟩ ⟨14,1,2⟩ plan0230 0 0 = true := by decide +kernel
theorem block0231_0_0 : evaluate ⟨18,2,2⟩ ⟨14,2,1⟩ plan0231 0 0 = true := by decide +kernel
theorem block0232_2_0 : evaluate ⟨18,2,2⟩ ⟨6,1,2⟩ plan0232 2 0 = true := by decide +kernel
theorem block0232_2_1 : evaluate ⟨18,2,2⟩ ⟨6,1,2⟩ plan0232 2 1 = true := by decide +kernel
theorem block0232_3_4 : evaluate ⟨18,2,2⟩ ⟨6,1,2⟩ plan0232 3 4 = true := by decide +kernel
theorem block0232_3_5 : evaluate ⟨18,2,2⟩ ⟨6,1,2⟩ plan0232 3 5 = true := by decide +kernel
theorem block0232_3_6 : evaluate ⟨18,2,2⟩ ⟨6,1,2⟩ plan0232 3 6 = true := by decide +kernel
theorem block0232_3_7 : evaluate ⟨18,2,2⟩ ⟨6,1,2⟩ plan0232 3 7 = true := by decide +kernel
theorem block0233_2_0 : evaluate ⟨18,2,2⟩ ⟨6,2,1⟩ plan0233 2 0 = true := by decide +kernel
theorem block0233_2_1 : evaluate ⟨18,2,2⟩ ⟨6,2,1⟩ plan0233 2 1 = true := by decide +kernel
theorem block0233_3_4 : evaluate ⟨18,2,2⟩ ⟨6,2,1⟩ plan0233 3 4 = true := by decide +kernel
theorem block0233_3_5 : evaluate ⟨18,2,2⟩ ⟨6,2,1⟩ plan0233 3 5 = true := by decide +kernel

end Diffraction.Enumeration.Checks
