import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (18, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0005_8_161 : evaluate ⟨18,2,2⟩ ⟨6,1,1⟩ plan0005 8 161 = true := by decide +kernel
theorem block0005_7_81 : evaluate ⟨18,2,2⟩ ⟨6,1,1⟩ plan0005 7 81 = true := by decide +kernel
theorem block0005_6_41 : evaluate ⟨18,2,2⟩ ⟨6,1,1⟩ plan0005 6 41 = true := by decide +kernel
theorem block0005_5_21 : evaluate ⟨18,2,2⟩ ⟨6,1,1⟩ plan0005 5 21 = true := by decide +kernel
theorem block0005_4_11 : evaluate ⟨18,2,2⟩ ⟨6,1,1⟩ plan0005 4 11 = true := by decide +kernel
theorem block0005_4_12 : evaluate ⟨18,2,2⟩ ⟨6,1,1⟩ plan0005 4 12 = true := by decide +kernel
theorem block0005_5_26 : evaluate ⟨18,2,2⟩ ⟨6,1,1⟩ plan0005 5 26 = true := by decide +kernel
theorem block0005_6_54 : evaluate ⟨18,2,2⟩ ⟨6,1,1⟩ plan0005 6 54 = true := by decide +kernel
theorem block0005_6_55 : evaluate ⟨18,2,2⟩ ⟨6,1,1⟩ plan0005 6 55 = true := by decide +kernel
theorem block0005_5_28 : evaluate ⟨18,2,2⟩ ⟨6,1,1⟩ plan0005 5 28 = true := by decide +kernel
theorem block0005_6_58 : evaluate ⟨18,2,2⟩ ⟨6,1,1⟩ plan0005 6 58 = true := by decide +kernel
theorem block0005_6_59 : evaluate ⟨18,2,2⟩ ⟨6,1,1⟩ plan0005 6 59 = true := by decide +kernel
theorem block0005_4_15 : evaluate ⟨18,2,2⟩ ⟨6,1,1⟩ plan0005 4 15 = true := by decide +kernel
theorem block0010_1_0 : evaluate ⟨18,2,2⟩ ⟨13,2,2⟩ plan0010 1 0 = true := by decide +kernel
theorem block0010_4_8 : evaluate ⟨18,2,2⟩ ⟨13,2,2⟩ plan0010 4 8 = true := by decide +kernel
theorem block0010_4_9 : evaluate ⟨18,2,2⟩ ⟨13,2,2⟩ plan0010 4 9 = true := by decide +kernel
theorem block0010_4_10 : evaluate ⟨18,2,2⟩ ⟨13,2,2⟩ plan0010 4 10 = true := by decide +kernel
theorem block0010_4_11 : evaluate ⟨18,2,2⟩ ⟨13,2,2⟩ plan0010 4 11 = true := by decide +kernel
theorem block0010_3_6 : evaluate ⟨18,2,2⟩ ⟨13,2,2⟩ plan0010 3 6 = true := by decide +kernel
theorem block0010_3_7 : evaluate ⟨18,2,2⟩ ⟨13,2,2⟩ plan0010 3 7 = true := by decide +kernel
theorem block0011_1_0 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 1 0 = true := by decide +kernel
theorem block0011_5_16 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 5 16 = true := by decide +kernel
theorem block0011_7_68 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 7 68 = true := by decide +kernel
theorem block0011_7_69 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 7 69 = true := by decide +kernel
theorem block0011_6_35 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 6 35 = true := by decide +kernel

end Diffraction.Enumeration.Checks
