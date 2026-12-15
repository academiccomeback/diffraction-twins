import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0300_4_12 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 4 12 = true := by decide +kernel
theorem block0300_4_13 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 4 13 = true := by decide +kernel
theorem block0300_4_14 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 4 14 = true := by decide +kernel
theorem block0300_5_30 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 5 30 = true := by decide +kernel
theorem block0300_5_31 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 5 31 = true := by decide +kernel
theorem block0301_2_0 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 2 0 = true := by decide +kernel
theorem block0301_4_4 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 4 4 = true := by decide +kernel
theorem block0301_7_40 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 7 40 = true := by decide +kernel
theorem block0301_7_41 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 7 41 = true := by decide +kernel
theorem block0301_6_21 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 6 21 = true := by decide +kernel
theorem block0301_6_22 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 6 22 = true := by decide +kernel
theorem block0301_6_23 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 6 23 = true := by decide +kernel
theorem block0301_8_96 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 8 96 = true := by decide +kernel
theorem block0301_8_97 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 8 97 = true := by decide +kernel
theorem block0301_7_49 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 7 49 = true := by decide +kernel
theorem block0301_6_25 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 6 25 = true := by decide +kernel
theorem block0301_6_26 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 6 26 = true := by decide +kernel
theorem block0301_6_27 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 6 27 = true := by decide +kernel
theorem block0301_7_56 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 7 56 = true := by decide +kernel
theorem block0301_7_57 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 7 57 = true := by decide +kernel
theorem block0301_6_29 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 6 29 = true := by decide +kernel
theorem block0301_5_15 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 5 15 = true := by decide +kernel
theorem block0301_4_8 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 4 8 = true := by decide +kernel
theorem block0301_8_144 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 8 144 = true := by decide +kernel
theorem block0301_8_145 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 8 145 = true := by decide +kernel

end Diffraction.Enumeration.Checks
