import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 5, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0311_3_7 : evaluate ⟨11,5,1⟩ ⟨7,4,1⟩ plan0311 3 7 = true := by decide +kernel
theorem block0414_0_0 : evaluate ⟨11,5,1⟩ ⟨3,3,1⟩ plan0414 0 0 = true := by decide +kernel
theorem block0415_0_0 : evaluate ⟨11,5,1⟩ ⟨4,3,1⟩ plan0415 0 0 = true := by decide +kernel
theorem block0416_2_0 : evaluate ⟨11,5,1⟩ ⟨5,3,1⟩ plan0416 2 0 = true := by decide +kernel
theorem block0416_2_1 : evaluate ⟨11,5,1⟩ ⟨5,3,1⟩ plan0416 2 1 = true := by decide +kernel
theorem block0416_2_2 : evaluate ⟨11,5,1⟩ ⟨5,3,1⟩ plan0416 2 2 = true := by decide +kernel
theorem block0416_3_6 : evaluate ⟨11,5,1⟩ ⟨5,3,1⟩ plan0416 3 6 = true := by decide +kernel
theorem block0416_4_14 : evaluate ⟨11,5,1⟩ ⟨5,3,1⟩ plan0416 4 14 = true := by decide +kernel
theorem block0416_4_15 : evaluate ⟨11,5,1⟩ ⟨5,3,1⟩ plan0416 4 15 = true := by decide +kernel
theorem block0417_3_0 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 3 0 = true := by decide +kernel
theorem block0417_4_2 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 4 2 = true := by decide +kernel
theorem block0417_4_3 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 4 3 = true := by decide +kernel
theorem block0417_3_2 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 3 2 = true := by decide +kernel
theorem block0417_5_12 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 5 12 = true := by decide +kernel
theorem block0417_5_13 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 5 13 = true := by decide +kernel
theorem block0417_5_14 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 5 14 = true := by decide +kernel
theorem block0417_5_15 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 5 15 = true := by decide +kernel
theorem block0417_4_8 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 4 8 = true := by decide +kernel
theorem block0417_5_18 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 5 18 = true := by decide +kernel
theorem block0417_5_19 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 5 19 = true := by decide +kernel
theorem block0417_4_10 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 4 10 = true := by decide +kernel
theorem block0417_5_22 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 5 22 = true := by decide +kernel
theorem block0417_5_23 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 5 23 = true := by decide +kernel
theorem block0417_4_12 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 4 12 = true := by decide +kernel

end Diffraction.Enumeration.Checks
