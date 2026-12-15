import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 5, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1071_3_3 : evaluate ⟨7,5,2⟩ ⟨3,3,2⟩ plan1071 3 3 = true := by decide +kernel
theorem block1071_3_4 : evaluate ⟨7,5,2⟩ ⟨3,3,2⟩ plan1071 3 4 = true := by decide +kernel
theorem block1071_3_5 : evaluate ⟨7,5,2⟩ ⟨3,3,2⟩ plan1071 3 5 = true := by decide +kernel
theorem block1071_3_6 : evaluate ⟨7,5,2⟩ ⟨3,3,2⟩ plan1071 3 6 = true := by decide +kernel
theorem block1071_4_14 : evaluate ⟨7,5,2⟩ ⟨3,3,2⟩ plan1071 4 14 = true := by decide +kernel
theorem block1071_4_15 : evaluate ⟨7,5,2⟩ ⟨3,3,2⟩ plan1071 4 15 = true := by decide +kernel
theorem block1077_4_0 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 4 0 = true := by decide +kernel
theorem block1077_4_1 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 4 1 = true := by decide +kernel
theorem block1077_4_2 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 4 2 = true := by decide +kernel
theorem block1077_4_3 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 4 3 = true := by decide +kernel
theorem block1077_4_4 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 4 4 = true := by decide +kernel
theorem block1077_4_5 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 4 5 = true := by decide +kernel
theorem block1077_4_6 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 4 6 = true := by decide +kernel
theorem block1077_4_7 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 4 7 = true := by decide +kernel
theorem block1077_5_16 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 5 16 = true := by decide +kernel
theorem block1077_5_17 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 5 17 = true := by decide +kernel
theorem block1077_4_9 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 4 9 = true := by decide +kernel
theorem block1077_4_10 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 4 10 = true := by decide +kernel
theorem block1077_5_22 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 5 22 = true := by decide +kernel
theorem block1077_5_23 : evaluate ⟨7,5,2⟩ ⟨6,3,1⟩ plan1077 5 23 = true := by decide +kernel

end Diffraction.Enumeration.Checks
