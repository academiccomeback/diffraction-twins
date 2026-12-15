import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 5, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0473_3_4 : evaluate ⟨11,5,1⟩ ⟨6,4,1⟩ plan0473 3 4 = true := by decide +kernel
theorem block0473_3_5 : evaluate ⟨11,5,1⟩ ⟨6,4,1⟩ plan0473 3 5 = true := by decide +kernel
theorem block0473_3_6 : evaluate ⟨11,5,1⟩ ⟨6,4,1⟩ plan0473 3 6 = true := by decide +kernel
theorem block0473_4_14 : evaluate ⟨11,5,1⟩ ⟨6,4,1⟩ plan0473 4 14 = true := by decide +kernel
theorem block0473_4_15 : evaluate ⟨11,5,1⟩ ⟨6,4,1⟩ plan0473 4 15 = true := by decide +kernel
theorem block0474_3_0 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 3 0 = true := by decide +kernel
theorem block0474_3_1 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 3 1 = true := by decide +kernel
theorem block0474_3_2 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 3 2 = true := by decide +kernel
theorem block0474_4_6 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 4 6 = true := by decide +kernel
theorem block0474_4_7 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 4 7 = true := by decide +kernel
theorem block0474_3_4 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 3 4 = true := by decide +kernel
theorem block0474_4_10 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 4 10 = true := by decide +kernel
theorem block0474_4_11 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 4 11 = true := by decide +kernel
theorem block0474_4_12 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 4 12 = true := by decide +kernel
theorem block0474_4_13 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 4 13 = true := by decide +kernel
theorem block0474_4_14 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 4 14 = true := by decide +kernel
theorem block0474_5_30 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 5 30 = true := by decide +kernel
theorem block0474_6_62 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 6 62 = true := by decide +kernel
theorem block0474_6_63 : evaluate ⟨11,5,1⟩ ⟨7,2,1⟩ plan0474 6 63 = true := by decide +kernel
theorem block0608_0_0 : evaluate ⟨11,5,1⟩ ⟨6,5,1⟩ plan0608 0 0 = true := by decide +kernel
theorem block0610_0_0 : evaluate ⟨11,5,1⟩ ⟨7,1,1⟩ plan0610 0 0 = true := by decide +kernel
theorem block0656_1_0 : evaluate ⟨11,5,1⟩ ⟨5,4,1⟩ plan0656 1 0 = true := by decide +kernel
theorem block0656_2_2 : evaluate ⟨11,5,1⟩ ⟨5,4,1⟩ plan0656 2 2 = true := by decide +kernel
theorem block0656_2_3 : evaluate ⟨11,5,1⟩ ⟨5,4,1⟩ plan0656 2 3 = true := by decide +kernel
theorem block0657_1_0 : evaluate ⟨11,5,1⟩ ⟨8,2,1⟩ plan0657 1 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
