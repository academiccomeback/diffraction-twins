import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0853_7_122 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 122 = true := by decide +kernel
theorem block0853_7_123 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 123 = true := by decide +kernel
theorem block0853_7_124 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 124 = true := by decide +kernel
theorem block0853_7_125 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 125 = true := by decide +kernel
theorem block0853_7_126 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 126 = true := by decide +kernel
theorem block0853_7_127 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 127 = true := by decide +kernel
theorem block0854_3_0 : evaluate ⟨6,4,3⟩ ⟨5,2,2⟩ plan0854 3 0 = true := by decide +kernel
theorem block0854_3_1 : evaluate ⟨6,4,3⟩ ⟨5,2,2⟩ plan0854 3 1 = true := by decide +kernel
theorem block0854_3_2 : evaluate ⟨6,4,3⟩ ⟨5,2,2⟩ plan0854 3 2 = true := by decide +kernel
theorem block0854_4_6 : evaluate ⟨6,4,3⟩ ⟨5,2,2⟩ plan0854 4 6 = true := by decide +kernel
theorem block0854_4_7 : evaluate ⟨6,4,3⟩ ⟨5,2,2⟩ plan0854 4 7 = true := by decide +kernel
theorem block0854_3_4 : evaluate ⟨6,4,3⟩ ⟨5,2,2⟩ plan0854 3 4 = true := by decide +kernel
theorem block0854_4_10 : evaluate ⟨6,4,3⟩ ⟨5,2,2⟩ plan0854 4 10 = true := by decide +kernel
theorem block0854_4_11 : evaluate ⟨6,4,3⟩ ⟨5,2,2⟩ plan0854 4 11 = true := by decide +kernel
theorem block0854_4_12 : evaluate ⟨6,4,3⟩ ⟨5,2,2⟩ plan0854 4 12 = true := by decide +kernel
theorem block0854_4_13 : evaluate ⟨6,4,3⟩ ⟨5,2,2⟩ plan0854 4 13 = true := by decide +kernel
theorem block0854_4_14 : evaluate ⟨6,4,3⟩ ⟨5,2,2⟩ plan0854 4 14 = true := by decide +kernel
theorem block0854_4_15 : evaluate ⟨6,4,3⟩ ⟨5,2,2⟩ plan0854 4 15 = true := by decide +kernel
theorem block1032_0_0 : evaluate ⟨6,4,3⟩ ⟨3,4,3⟩ plan1032 0 0 = true := by decide +kernel
theorem block1037_0_0 : evaluate ⟨6,4,3⟩ ⟨5,1,1⟩ plan1037 0 0 = true := by decide +kernel
theorem block1086_0_0 : evaluate ⟨6,4,3⟩ ⟨4,2,3⟩ plan1086 0 0 = true := by decide +kernel
theorem block1091_1_0 : evaluate ⟨6,4,3⟩ ⟨4,3,1⟩ plan1091 1 0 = true := by decide +kernel
theorem block1091_2_2 : evaluate ⟨6,4,3⟩ ⟨4,3,1⟩ plan1091 2 2 = true := by decide +kernel

end Diffraction.Enumeration.Checks
