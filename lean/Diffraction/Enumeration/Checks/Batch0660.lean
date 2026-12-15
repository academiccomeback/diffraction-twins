import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (18, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0220_5_27 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 27 = true := by decide +kernel
theorem block0220_5_28 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 28 = true := by decide +kernel
theorem block0220_5_29 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 29 = true := by decide +kernel
theorem block0220_5_30 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 30 = true := by decide +kernel
theorem block0220_6_62 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 6 62 = true := by decide +kernel
theorem block0220_6_63 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 6 63 = true := by decide +kernel
theorem block0221_0_0 : evaluate ⟨18,2,2⟩ ⟨13,1,2⟩ plan0221 0 0 = true := by decide +kernel
theorem block0222_0_0 : evaluate ⟨18,2,2⟩ ⟨13,2,1⟩ plan0222 0 0 = true := by decide +kernel
theorem block0228_3_0 : evaluate ⟨18,2,2⟩ ⟨7,1,2⟩ plan0228 3 0 = true := by decide +kernel
theorem block0228_3_1 : evaluate ⟨18,2,2⟩ ⟨7,1,2⟩ plan0228 3 1 = true := by decide +kernel
theorem block0228_3_2 : evaluate ⟨18,2,2⟩ ⟨7,1,2⟩ plan0228 3 2 = true := by decide +kernel
theorem block0228_3_3 : evaluate ⟨18,2,2⟩ ⟨7,1,2⟩ plan0228 3 3 = true := by decide +kernel
theorem block0228_4_8 : evaluate ⟨18,2,2⟩ ⟨7,1,2⟩ plan0228 4 8 = true := by decide +kernel
theorem block0228_4_9 : evaluate ⟨18,2,2⟩ ⟨7,1,2⟩ plan0228 4 9 = true := by decide +kernel
theorem block0228_4_10 : evaluate ⟨18,2,2⟩ ⟨7,1,2⟩ plan0228 4 10 = true := by decide +kernel
theorem block0228_4_11 : evaluate ⟨18,2,2⟩ ⟨7,1,2⟩ plan0228 4 11 = true := by decide +kernel
theorem block0228_4_12 : evaluate ⟨18,2,2⟩ ⟨7,1,2⟩ plan0228 4 12 = true := by decide +kernel
theorem block0228_4_13 : evaluate ⟨18,2,2⟩ ⟨7,1,2⟩ plan0228 4 13 = true := by decide +kernel
theorem block0228_4_14 : evaluate ⟨18,2,2⟩ ⟨7,1,2⟩ plan0228 4 14 = true := by decide +kernel
theorem block0228_4_15 : evaluate ⟨18,2,2⟩ ⟨7,1,2⟩ plan0228 4 15 = true := by decide +kernel

end Diffraction.Enumeration.Checks
