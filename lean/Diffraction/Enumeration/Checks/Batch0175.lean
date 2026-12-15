import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0592_0_0 : evaluate ⟨5,4,3⟩ ⟨4,3,3⟩ plan0592 0 0 = true := by decide +kernel
theorem block0602_1_0 : evaluate ⟨5,4,3⟩ ⟨3,2,1⟩ plan0602 1 0 = true := by decide +kernel
theorem block0602_1_1 : evaluate ⟨5,4,3⟩ ⟨3,2,1⟩ plan0602 1 1 = true := by decide +kernel
theorem block1000_0_0 : evaluate ⟨5,4,3⟩ ⟨4,4,2⟩ plan1000 0 0 = true := by decide +kernel
theorem block1011_0_0 : evaluate ⟨5,4,3⟩ ⟨3,1,2⟩ plan1011 0 0 = true := by decide +kernel
theorem block1012_0_0 : evaluate ⟨5,4,3⟩ ⟨5,3,2⟩ plan1012 0 0 = true := by decide +kernel
theorem block1116_0_0 : evaluate ⟨5,4,3⟩ ⟨4,1,1⟩ plan1116 0 0 = true := by decide +kernel
theorem block1130_4_0 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 0 = true := by decide +kernel
theorem block1130_4_1 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 1 = true := by decide +kernel
theorem block1130_4_2 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 2 = true := by decide +kernel
theorem block1130_4_3 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 3 = true := by decide +kernel
theorem block1130_4_4 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 4 = true := by decide +kernel
theorem block1130_4_5 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 5 = true := by decide +kernel
theorem block1130_4_6 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 6 = true := by decide +kernel
theorem block1130_4_7 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 7 = true := by decide +kernel
theorem block1130_4_8 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 8 = true := by decide +kernel
theorem block1130_4_9 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 9 = true := by decide +kernel
theorem block1130_4_10 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 10 = true := by decide +kernel
theorem block1130_4_11 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 11 = true := by decide +kernel
theorem block1130_4_12 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 12 = true := by decide +kernel
theorem block1130_4_13 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 13 = true := by decide +kernel
theorem block1130_4_14 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 14 = true := by decide +kernel
theorem block1130_4_15 : evaluate ⟨5,4,3⟩ ⟨3,2,2⟩ plan1130 4 15 = true := by decide +kernel
theorem block1131_1_0 : evaluate ⟨5,4,3⟩ ⟨4,3,2⟩ plan1131 1 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
