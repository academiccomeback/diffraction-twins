import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (18, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0000_1_0 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 1 0 = true := by decide +kernel
theorem block0000_3_4 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 3 4 = true := by decide +kernel
theorem block0000_8_160 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 8 160 = true := by decide +kernel
theorem block0000_8_161 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 8 161 = true := by decide +kernel
theorem block0000_7_81 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 7 81 = true := by decide +kernel
theorem block0000_6_41 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 6 41 = true := by decide +kernel
theorem block0000_5_21 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 5 21 = true := by decide +kernel
theorem block0000_5_22 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 5 22 = true := by decide +kernel
theorem block0000_5_23 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 5 23 = true := by decide +kernel
theorem block0000_8_192 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 8 192 = true := by decide +kernel
theorem block0000_8_193 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 8 193 = true := by decide +kernel
theorem block0000_7_97 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 7 97 = true := by decide +kernel
theorem block0000_6_49 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 6 49 = true := by decide +kernel
theorem block0000_5_25 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 5 25 = true := by decide +kernel
theorem block0000_5_26 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 5 26 = true := by decide +kernel
theorem block0000_5_27 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 5 27 = true := by decide +kernel
theorem block0000_3_7 : evaluate ⟨18,2,2⟩ ⟨4,1,1⟩ plan0000 3 7 = true := by decide +kernel
theorem block0001_1_0 : evaluate ⟨18,2,2⟩ ⟨15,2,2⟩ plan0001 1 0 = true := by decide +kernel
theorem block0001_3_4 : evaluate ⟨18,2,2⟩ ⟨15,2,2⟩ plan0001 3 4 = true := by decide +kernel
theorem block0001_4_10 : evaluate ⟨18,2,2⟩ ⟨15,2,2⟩ plan0001 4 10 = true := by decide +kernel
theorem block0001_7_88 : evaluate ⟨18,2,2⟩ ⟨15,2,2⟩ plan0001 7 88 = true := by decide +kernel
theorem block0001_7_89 : evaluate ⟨18,2,2⟩ ⟨15,2,2⟩ plan0001 7 89 = true := by decide +kernel
theorem block0001_6_45 : evaluate ⟨18,2,2⟩ ⟨15,2,2⟩ plan0001 6 45 = true := by decide +kernel
theorem block0001_5_23 : evaluate ⟨18,2,2⟩ ⟨15,2,2⟩ plan0001 5 23 = true := by decide +kernel
theorem block0001_4_12 : evaluate ⟨18,2,2⟩ ⟨15,2,2⟩ plan0001 4 12 = true := by decide +kernel
theorem block0001_7_104 : evaluate ⟨18,2,2⟩ ⟨15,2,2⟩ plan0001 7 104 = true := by decide +kernel
theorem block0001_7_105 : evaluate ⟨18,2,2⟩ ⟨15,2,2⟩ plan0001 7 105 = true := by decide +kernel
theorem block0001_6_53 : evaluate ⟨18,2,2⟩ ⟨15,2,2⟩ plan0001 6 53 = true := by decide +kernel
theorem block0001_5_27 : evaluate ⟨18,2,2⟩ ⟨15,2,2⟩ plan0001 5 27 = true := by decide +kernel
theorem block0001_3_7 : evaluate ⟨18,2,2⟩ ⟨15,2,2⟩ plan0001 3 7 = true := by decide +kernel
theorem block0002_1_0 : evaluate ⟨18,2,2⟩ ⟨5,1,1⟩ plan0002 1 0 = true := by decide +kernel
theorem block0002_4_8 : evaluate ⟨18,2,2⟩ ⟨5,1,1⟩ plan0002 4 8 = true := by decide +kernel

end Diffraction.Enumeration.Checks
