import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 5, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0072_0_0 : evaluate ⟨11,5,1⟩ ⟨4,1,1⟩ plan0072 0 0 = true := by decide +kernel
theorem block0096_1_0 : evaluate ⟨11,5,1⟩ ⟨3,2,1⟩ plan0096 1 0 = true := by decide +kernel
theorem block0096_2_2 : evaluate ⟨11,5,1⟩ ⟨3,2,1⟩ plan0096 2 2 = true := by decide +kernel
theorem block0096_2_3 : evaluate ⟨11,5,1⟩ ⟨3,2,1⟩ plan0096 2 3 = true := by decide +kernel
theorem block0097_0_0 : evaluate ⟨11,5,1⟩ ⟨10,4,1⟩ plan0097 0 0 = true := by decide +kernel
theorem block0136_0_0 : evaluate ⟨11,5,1⟩ ⟨8,5,1⟩ plan0136 0 0 = true := by decide +kernel
theorem block0139_0_0 : evaluate ⟨11,5,1⟩ ⟨5,1,1⟩ plan0139 0 0 = true := by decide +kernel
theorem block0145_1_0 : evaluate ⟨11,5,1⟩ ⟨4,2,1⟩ plan0145 1 0 = true := by decide +kernel
theorem block0145_2_2 : evaluate ⟨11,5,1⟩ ⟨4,2,1⟩ plan0145 2 2 = true := by decide +kernel
theorem block0145_2_3 : evaluate ⟨11,5,1⟩ ⟨4,2,1⟩ plan0145 2 3 = true := by decide +kernel
theorem block0146_0_0 : evaluate ⟨11,5,1⟩ ⟨9,4,1⟩ plan0146 0 0 = true := by decide +kernel
theorem block0188_3_0 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 3 0 = true := by decide +kernel
theorem block0188_4_2 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 4 2 = true := by decide +kernel
theorem block0188_5_6 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 5 6 = true := by decide +kernel
theorem block0188_5_7 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 5 7 = true := by decide +kernel
theorem block0188_3_2 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 3 2 = true := by decide +kernel
theorem block0188_4_6 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 4 6 = true := by decide +kernel
theorem block0188_5_14 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 5 14 = true := by decide +kernel
theorem block0188_5_15 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 5 15 = true := by decide +kernel
theorem block0188_4_8 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 4 8 = true := by decide +kernel
theorem block0188_4_9 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 4 9 = true := by decide +kernel
theorem block0188_4_10 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 4 10 = true := by decide +kernel
theorem block0188_5_22 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 5 22 = true := by decide +kernel
theorem block0188_5_23 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 5 23 = true := by decide +kernel
theorem block0188_4_12 : evaluate ⟨11,5,1⟩ ⟨5,2,1⟩ plan0188 4 12 = true := by decide +kernel

end Diffraction.Enumeration.Checks
