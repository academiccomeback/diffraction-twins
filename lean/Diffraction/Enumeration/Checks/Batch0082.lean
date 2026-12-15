import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0461_8_242 : evaluate ⟨6,9,1⟩ ⟨5,6,1⟩ plan0461 8 242 = true := by decide +kernel
theorem block0461_8_243 : evaluate ⟨6,9,1⟩ ⟨5,6,1⟩ plan0461 8 243 = true := by decide +kernel
theorem block0461_7_122 : evaluate ⟨6,9,1⟩ ⟨5,6,1⟩ plan0461 7 122 = true := by decide +kernel
theorem block0461_7_123 : evaluate ⟨6,9,1⟩ ⟨5,6,1⟩ plan0461 7 123 = true := by decide +kernel
theorem block0461_8_248 : evaluate ⟨6,9,1⟩ ⟨5,6,1⟩ plan0461 8 248 = true := by decide +kernel
theorem block0461_8_249 : evaluate ⟨6,9,1⟩ ⟨5,6,1⟩ plan0461 8 249 = true := by decide +kernel
theorem block0461_7_125 : evaluate ⟨6,9,1⟩ ⟨5,6,1⟩ plan0461 7 125 = true := by decide +kernel
theorem block0461_6_63 : evaluate ⟨6,9,1⟩ ⟨5,6,1⟩ plan0461 6 63 = true := by decide +kernel
theorem block0626_7_0 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 0 = true := by decide +kernel
theorem block0626_7_1 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 1 = true := by decide +kernel
theorem block0626_6_1 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 6 1 = true := by decide +kernel
theorem block0626_6_2 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 6 2 = true := by decide +kernel
theorem block0626_6_3 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 6 3 = true := by decide +kernel
theorem block0626_7_8 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 8 = true := by decide +kernel
theorem block0626_7_9 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 9 = true := by decide +kernel
theorem block0626_7_10 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 10 = true := by decide +kernel
theorem block0626_7_11 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 11 = true := by decide +kernel
theorem block0626_7_12 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 12 = true := by decide +kernel
theorem block0626_7_13 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 13 = true := by decide +kernel
theorem block0626_6_7 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 6 7 = true := by decide +kernel
theorem block0626_7_16 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 16 = true := by decide +kernel
theorem block0626_7_17 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 17 = true := by decide +kernel
theorem block0626_7_18 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 18 = true := by decide +kernel

end Diffraction.Enumeration.Checks
