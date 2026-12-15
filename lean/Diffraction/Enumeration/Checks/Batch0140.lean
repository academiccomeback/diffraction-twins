import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 5, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0417_5_26 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 5 26 = true := by decide +kernel
theorem block0417_5_27 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 5 27 = true := by decide +kernel
theorem block0417_5_28 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 5 28 = true := by decide +kernel
theorem block0417_5_29 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 5 29 = true := by decide +kernel
theorem block0417_6_60 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 6 60 = true := by decide +kernel
theorem block0417_6_61 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 6 61 = true := by decide +kernel
theorem block0417_6_62 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 6 62 = true := by decide +kernel
theorem block0417_6_63 : evaluate ⟨11,5,1⟩ ⟨6,3,1⟩ plan0417 6 63 = true := by decide +kernel
theorem block0418_2_0 : evaluate ⟨11,5,1⟩ ⟨7,3,1⟩ plan0418 2 0 = true := by decide +kernel
theorem block0418_3_2 : evaluate ⟨11,5,1⟩ ⟨7,3,1⟩ plan0418 3 2 = true := by decide +kernel
theorem block0418_3_3 : evaluate ⟨11,5,1⟩ ⟨7,3,1⟩ plan0418 3 3 = true := by decide +kernel
theorem block0418_3_4 : evaluate ⟨11,5,1⟩ ⟨7,3,1⟩ plan0418 3 4 = true := by decide +kernel
theorem block0418_3_5 : evaluate ⟨11,5,1⟩ ⟨7,3,1⟩ plan0418 3 5 = true := by decide +kernel
theorem block0418_3_6 : evaluate ⟨11,5,1⟩ ⟨7,3,1⟩ plan0418 3 6 = true := by decide +kernel
theorem block0418_4_14 : evaluate ⟨11,5,1⟩ ⟨7,3,1⟩ plan0418 4 14 = true := by decide +kernel
theorem block0418_4_15 : evaluate ⟨11,5,1⟩ ⟨7,3,1⟩ plan0418 4 15 = true := by decide +kernel
theorem block0419_1_0 : evaluate ⟨11,5,1⟩ ⟨8,3,1⟩ plan0419 1 0 = true := by decide +kernel
theorem block0419_2_2 : evaluate ⟨11,5,1⟩ ⟨8,3,1⟩ plan0419 2 2 = true := by decide +kernel
theorem block0419_2_3 : evaluate ⟨11,5,1⟩ ⟨8,3,1⟩ plan0419 2 3 = true := by decide +kernel
theorem block0420_0_0 : evaluate ⟨11,5,1⟩ ⟨9,3,1⟩ plan0420 0 0 = true := by decide +kernel
theorem block0421_0_0 : evaluate ⟨11,5,1⟩ ⟨10,3,1⟩ plan0421 0 0 = true := by decide +kernel
theorem block0473_2_0 : evaluate ⟨11,5,1⟩ ⟨6,4,1⟩ plan0473 2 0 = true := by decide +kernel
theorem block0473_3_2 : evaluate ⟨11,5,1⟩ ⟨6,4,1⟩ plan0473 3 2 = true := by decide +kernel
theorem block0473_4_6 : evaluate ⟨11,5,1⟩ ⟨6,4,1⟩ plan0473 4 6 = true := by decide +kernel
theorem block0473_4_7 : evaluate ⟨11,5,1⟩ ⟨6,4,1⟩ plan0473 4 7 = true := by decide +kernel

end Diffraction.Enumeration.Checks
