import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0510_5_26 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 5 26 = true := by decide +kernel
theorem block0510_6_54 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 54 = true := by decide +kernel
theorem block0510_6_55 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 55 = true := by decide +kernel
theorem block0510_5_28 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 5 28 = true := by decide +kernel
theorem block0510_6_58 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 58 = true := by decide +kernel
theorem block0510_6_59 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 59 = true := by decide +kernel
theorem block0510_5_30 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 5 30 = true := by decide +kernel
theorem block0510_6_62 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 62 = true := by decide +kernel
theorem block0510_6_63 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 63 = true := by decide +kernel
theorem block0558_0_0 : evaluate ⟨9,4,2⟩ ⟨8,4,1⟩ plan0558 0 0 = true := by decide +kernel
theorem block0563_0_0 : evaluate ⟨9,4,2⟩ ⟨3,1,2⟩ plan0563 0 0 = true := by decide +kernel
theorem block0585_3_0 : evaluate ⟨9,4,2⟩ ⟨5,2,2⟩ plan0585 3 0 = true := by decide +kernel
theorem block0585_4_2 : evaluate ⟨9,4,2⟩ ⟨5,2,2⟩ plan0585 4 2 = true := by decide +kernel
theorem block0585_4_3 : evaluate ⟨9,4,2⟩ ⟨5,2,2⟩ plan0585 4 3 = true := by decide +kernel
theorem block0585_4_4 : evaluate ⟨9,4,2⟩ ⟨5,2,2⟩ plan0585 4 4 = true := by decide +kernel
theorem block0585_4_5 : evaluate ⟨9,4,2⟩ ⟨5,2,2⟩ plan0585 4 5 = true := by decide +kernel
theorem block0585_4_6 : evaluate ⟨9,4,2⟩ ⟨5,2,2⟩ plan0585 4 6 = true := by decide +kernel
theorem block0585_4_7 : evaluate ⟨9,4,2⟩ ⟨5,2,2⟩ plan0585 4 7 = true := by decide +kernel
theorem block0585_4_8 : evaluate ⟨9,4,2⟩ ⟨5,2,2⟩ plan0585 4 8 = true := by decide +kernel
theorem block0585_4_9 : evaluate ⟨9,4,2⟩ ⟨5,2,2⟩ plan0585 4 9 = true := by decide +kernel
theorem block0585_5_20 : evaluate ⟨9,4,2⟩ ⟨5,2,2⟩ plan0585 5 20 = true := by decide +kernel
theorem block0585_5_21 : evaluate ⟨9,4,2⟩ ⟨5,2,2⟩ plan0585 5 21 = true := by decide +kernel

end Diffraction.Enumeration.Checks
