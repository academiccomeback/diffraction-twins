import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 6, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0930_4_10 : evaluate ⟨6,6,2⟩ ⟨5,3,1⟩ plan0930 4 10 = true := by decide +kernel
theorem block0930_4_11 : evaluate ⟨6,6,2⟩ ⟨5,3,1⟩ plan0930 4 11 = true := by decide +kernel
theorem block0930_4_12 : evaluate ⟨6,6,2⟩ ⟨5,3,1⟩ plan0930 4 12 = true := by decide +kernel
theorem block0930_4_13 : evaluate ⟨6,6,2⟩ ⟨5,3,1⟩ plan0930 4 13 = true := by decide +kernel
theorem block0930_4_14 : evaluate ⟨6,6,2⟩ ⟨5,3,1⟩ plan0930 4 14 = true := by decide +kernel
theorem block0930_4_15 : evaluate ⟨6,6,2⟩ ⟨5,3,1⟩ plan0930 4 15 = true := by decide +kernel
theorem block0951_3_0 : evaluate ⟨6,6,2⟩ ⟨5,2,1⟩ plan0951 3 0 = true := by decide +kernel
theorem block0951_3_1 : evaluate ⟨6,6,2⟩ ⟨5,2,1⟩ plan0951 3 1 = true := by decide +kernel
theorem block0951_2_1 : evaluate ⟨6,6,2⟩ ⟨5,2,1⟩ plan0951 2 1 = true := by decide +kernel
theorem block0951_4_8 : evaluate ⟨6,6,2⟩ ⟨5,2,1⟩ plan0951 4 8 = true := by decide +kernel
theorem block0951_4_9 : evaluate ⟨6,6,2⟩ ⟨5,2,1⟩ plan0951 4 9 = true := by decide +kernel
theorem block0951_3_5 : evaluate ⟨6,6,2⟩ ⟨5,2,1⟩ plan0951 3 5 = true := by decide +kernel
theorem block0951_3_6 : evaluate ⟨6,6,2⟩ ⟨5,2,1⟩ plan0951 3 6 = true := by decide +kernel
theorem block0951_3_7 : evaluate ⟨6,6,2⟩ ⟨5,2,1⟩ plan0951 3 7 = true := by decide +kernel
theorem block1018_0_0 : evaluate ⟨6,6,2⟩ ⟨5,6,1⟩ plan1018 0 0 = true := by decide +kernel
theorem block1023_0_0 : evaluate ⟨6,6,2⟩ ⟨3,1,2⟩ plan1023 0 0 = true := by decide +kernel
theorem block1033_0_0 : evaluate ⟨6,6,2⟩ ⟨3,6,2⟩ plan1033 0 0 = true := by decide +kernel
theorem block1038_0_0 : evaluate ⟨6,6,2⟩ ⟨5,1,1⟩ plan1038 0 0 = true := by decide +kernel
theorem block1072_2_0 : evaluate ⟨6,6,2⟩ ⟨4,2,2⟩ plan1072 2 0 = true := by decide +kernel
theorem block1072_3_2 : evaluate ⟨6,6,2⟩ ⟨4,2,2⟩ plan1072 3 2 = true := by decide +kernel
theorem block1072_3_3 : evaluate ⟨6,6,2⟩ ⟨4,2,2⟩ plan1072 3 3 = true := by decide +kernel
theorem block1072_3_4 : evaluate ⟨6,6,2⟩ ⟨4,2,2⟩ plan1072 3 4 = true := by decide +kernel

end Diffraction.Enumeration.Checks
