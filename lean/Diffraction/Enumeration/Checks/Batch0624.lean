import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (18, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0011_5_18 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 5 18 = true := by decide +kernel
theorem block0011_5_19 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 5 19 = true := by decide +kernel
theorem block0011_7_80 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 7 80 = true := by decide +kernel
theorem block0011_7_81 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 7 81 = true := by decide +kernel
theorem block0011_6_41 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 6 41 = true := by decide +kernel
theorem block0011_5_21 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 5 21 = true := by decide +kernel
theorem block0011_5_22 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 5 22 = true := by decide +kernel
theorem block0011_5_23 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 5 23 = true := by decide +kernel
theorem block0011_5_24 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 5 24 = true := by decide +kernel
theorem block0011_5_25 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 5 25 = true := by decide +kernel
theorem block0011_5_26 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 5 26 = true := by decide +kernel
theorem block0011_6_54 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 6 54 = true := by decide +kernel
theorem block0011_6_55 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 6 55 = true := by decide +kernel
theorem block0011_5_28 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 5 28 = true := by decide +kernel
theorem block0011_5_29 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 5 29 = true := by decide +kernel
theorem block0011_6_60 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 6 60 = true := by decide +kernel
theorem block0011_6_61 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 6 61 = true := by decide +kernel
theorem block0011_5_31 : evaluate ⟨18,2,2⟩ ⟨7,1,1⟩ plan0011 5 31 = true := by decide +kernel
theorem block0018_1_0 : evaluate ⟨18,2,2⟩ ⟨12,2,2⟩ plan0018 1 0 = true := by decide +kernel
theorem block0018_3_4 : evaluate ⟨18,2,2⟩ ⟨12,2,2⟩ plan0018 3 4 = true := by decide +kernel
theorem block0018_3_5 : evaluate ⟨18,2,2⟩ ⟨12,2,2⟩ plan0018 3 5 = true := by decide +kernel
theorem block0018_3_6 : evaluate ⟨18,2,2⟩ ⟨12,2,2⟩ plan0018 3 6 = true := by decide +kernel
theorem block0018_3_7 : evaluate ⟨18,2,2⟩ ⟨12,2,2⟩ plan0018 3 7 = true := by decide +kernel
theorem block0019_1_0 : evaluate ⟨18,2,2⟩ ⟨8,1,1⟩ plan0019 1 0 = true := by decide +kernel
theorem block0019_5_16 : evaluate ⟨18,2,2⟩ ⟨8,1,1⟩ plan0019 5 16 = true := by decide +kernel

end Diffraction.Enumeration.Checks
