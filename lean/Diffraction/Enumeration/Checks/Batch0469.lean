import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 6, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1072_3_5 : evaluate ⟨6,6,2⟩ ⟨4,2,2⟩ plan1072 3 5 = true := by decide +kernel
theorem block1072_3_6 : evaluate ⟨6,6,2⟩ ⟨4,2,2⟩ plan1072 3 6 = true := by decide +kernel
theorem block1072_3_7 : evaluate ⟨6,6,2⟩ ⟨4,2,2⟩ plan1072 3 7 = true := by decide +kernel
theorem block1076_5_0 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 0 = true := by decide +kernel
theorem block1076_5_1 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 1 = true := by decide +kernel
theorem block1076_5_2 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 2 = true := by decide +kernel
theorem block1076_5_3 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 3 = true := by decide +kernel
theorem block1076_5_4 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 4 = true := by decide +kernel
theorem block1076_5_5 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 5 = true := by decide +kernel
theorem block1076_5_6 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 6 = true := by decide +kernel
theorem block1076_5_7 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 7 = true := by decide +kernel
theorem block1076_5_8 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 8 = true := by decide +kernel
theorem block1076_5_9 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 9 = true := by decide +kernel
theorem block1076_5_10 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 10 = true := by decide +kernel
theorem block1076_5_11 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 11 = true := by decide +kernel
theorem block1076_5_12 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 12 = true := by decide +kernel
theorem block1076_5_13 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 13 = true := by decide +kernel
theorem block1076_5_14 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 14 = true := by decide +kernel
theorem block1076_5_15 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 15 = true := by decide +kernel
theorem block1076_5_16 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 16 = true := by decide +kernel
theorem block1076_5_17 : evaluate ⟨6,6,2⟩ ⟨4,5,1⟩ plan1076 5 17 = true := by decide +kernel

end Diffraction.Enumeration.Checks
