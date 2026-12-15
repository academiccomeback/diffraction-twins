import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0237_3_6 : evaluate ⟨11,3,2⟩ ⟨5,2,1⟩ plan0237 3 6 = true := by decide +kernel
theorem block0237_3_7 : evaluate ⟨11,3,2⟩ ⟨5,2,1⟩ plan0237 3 7 = true := by decide +kernel
theorem block0273_0_0 : evaluate ⟨11,3,2⟩ ⟨6,3,2⟩ plan0273 0 0 = true := by decide +kernel
theorem block0276_1_0 : evaluate ⟨11,3,2⟩ ⟨7,1,1⟩ plan0276 1 0 = true := by decide +kernel
theorem block0276_2_2 : evaluate ⟨11,3,2⟩ ⟨7,1,1⟩ plan0276 2 2 = true := by decide +kernel
theorem block0276_2_3 : evaluate ⟨11,3,2⟩ ⟨7,1,1⟩ plan0276 2 3 = true := by decide +kernel
theorem block0340_0_0 : evaluate ⟨11,3,2⟩ ⟨7,2,2⟩ plan0340 0 0 = true := by decide +kernel
theorem block0354_3_0 : evaluate ⟨11,3,2⟩ ⟨6,2,1⟩ plan0354 3 0 = true := by decide +kernel
theorem block0354_3_1 : evaluate ⟨11,3,2⟩ ⟨6,2,1⟩ plan0354 3 1 = true := by decide +kernel
theorem block0354_3_2 : evaluate ⟨11,3,2⟩ ⟨6,2,1⟩ plan0354 3 2 = true := by decide +kernel
theorem block0354_3_3 : evaluate ⟨11,3,2⟩ ⟨6,2,1⟩ plan0354 3 3 = true := by decide +kernel
theorem block0354_4_8 : evaluate ⟨11,3,2⟩ ⟨6,2,1⟩ plan0354 4 8 = true := by decide +kernel
theorem block0354_4_9 : evaluate ⟨11,3,2⟩ ⟨6,2,1⟩ plan0354 4 9 = true := by decide +kernel
theorem block0354_4_10 : evaluate ⟨11,3,2⟩ ⟨6,2,1⟩ plan0354 4 10 = true := by decide +kernel
theorem block0354_4_11 : evaluate ⟨11,3,2⟩ ⟨6,2,1⟩ plan0354 4 11 = true := by decide +kernel
theorem block0354_4_12 : evaluate ⟨11,3,2⟩ ⟨6,2,1⟩ plan0354 4 12 = true := by decide +kernel
theorem block0354_4_13 : evaluate ⟨11,3,2⟩ ⟨6,2,1⟩ plan0354 4 13 = true := by decide +kernel
theorem block0354_4_14 : evaluate ⟨11,3,2⟩ ⟨6,2,1⟩ plan0354 4 14 = true := by decide +kernel
theorem block0354_4_15 : evaluate ⟨11,3,2⟩ ⟨6,2,1⟩ plan0354 4 15 = true := by decide +kernel
theorem block0498_1_0 : evaluate ⟨11,3,2⟩ ⟨6,2,2⟩ plan0498 1 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
