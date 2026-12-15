import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1180_2_3 : evaluate ⟨9,4,2⟩ ⟨3,3,2⟩ plan1180 2 3 = true := by decide +kernel
theorem block1194_3_0 : evaluate ⟨9,4,2⟩ ⟨8,2,1⟩ plan1194 3 0 = true := by decide +kernel
theorem block1194_3_1 : evaluate ⟨9,4,2⟩ ⟨8,2,1⟩ plan1194 3 1 = true := by decide +kernel
theorem block1194_3_2 : evaluate ⟨9,4,2⟩ ⟨8,2,1⟩ plan1194 3 2 = true := by decide +kernel
theorem block1194_3_3 : evaluate ⟨9,4,2⟩ ⟨8,2,1⟩ plan1194 3 3 = true := by decide +kernel
theorem block1194_4_8 : evaluate ⟨9,4,2⟩ ⟨8,2,1⟩ plan1194 4 8 = true := by decide +kernel
theorem block1194_4_9 : evaluate ⟨9,4,2⟩ ⟨8,2,1⟩ plan1194 4 9 = true := by decide +kernel
theorem block1194_4_10 : evaluate ⟨9,4,2⟩ ⟨8,2,1⟩ plan1194 4 10 = true := by decide +kernel
theorem block1194_4_11 : evaluate ⟨9,4,2⟩ ⟨8,2,1⟩ plan1194 4 11 = true := by decide +kernel
theorem block1194_4_12 : evaluate ⟨9,4,2⟩ ⟨8,2,1⟩ plan1194 4 12 = true := by decide +kernel
theorem block1194_4_13 : evaluate ⟨9,4,2⟩ ⟨8,2,1⟩ plan1194 4 13 = true := by decide +kernel
theorem block1194_4_14 : evaluate ⟨9,4,2⟩ ⟨8,2,1⟩ plan1194 4 14 = true := by decide +kernel
theorem block1194_4_15 : evaluate ⟨9,4,2⟩ ⟨8,2,1⟩ plan1194 4 15 = true := by decide +kernel
theorem block1240_0_0 : evaluate ⟨9,4,2⟩ ⟨5,4,1⟩ plan1240 0 0 = true := by decide +kernel
theorem block1253_0_0 : evaluate ⟨9,4,2⟩ ⟨6,1,2⟩ plan1253 0 0 = true := by decide +kernel
theorem block1472_0_0 : evaluate ⟨9,4,2⟩ ⟨4,4,1⟩ plan1472 0 0 = true := by decide +kernel
theorem block1487_0_0 : evaluate ⟨9,4,2⟩ ⟨7,1,2⟩ plan1487 0 0 = true := by decide +kernel
theorem block1614_0_0 : evaluate ⟨9,4,2⟩ ⟨3,4,2⟩ plan1614 0 0 = true := by decide +kernel
theorem block1617_0_0 : evaluate ⟨9,4,2⟩ ⟨8,1,1⟩ plan1617 0 0 = true := by decide +kernel
theorem block1700_0_0 : evaluate ⟨9,4,2⟩ ⟨8,1,2⟩ plan1700 0 0 = true := by decide +kernel
theorem block1708_0_0 : evaluate ⟨9,4,2⟩ ⟨3,4,1⟩ plan1708 0 0 = true := by decide +kernel
theorem block1787_0_0 : evaluate ⟨9,4,2⟩ ⟨9,2,1⟩ plan1787 0 0 = true := by decide +kernel
theorem block2037_0_0 : evaluate ⟨9,4,2⟩ ⟨9,1,2⟩ plan2037 0 0 = true := by decide +kernel
theorem block2351_0_0 : evaluate ⟨9,4,2⟩ ⟨9,1,1⟩ plan2351 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
