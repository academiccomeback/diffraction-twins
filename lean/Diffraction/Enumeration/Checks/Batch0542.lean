import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0364_1_1 : evaluate ⟨9,4,2⟩ ⟨3,3,1⟩ plan0364 1 1 = true := by decide +kernel
theorem block0428_1_0 : evaluate ⟨9,4,2⟩ ⟨7,2,2⟩ plan0428 1 0 = true := by decide +kernel
theorem block0428_1_1 : evaluate ⟨9,4,2⟩ ⟨7,2,2⟩ plan0428 1 1 = true := by decide +kernel
theorem block0431_3_0 : evaluate ⟨9,4,2⟩ ⟨4,3,1⟩ plan0431 3 0 = true := by decide +kernel
theorem block0431_3_1 : evaluate ⟨9,4,2⟩ ⟨4,3,1⟩ plan0431 3 1 = true := by decide +kernel
theorem block0431_3_2 : evaluate ⟨9,4,2⟩ ⟨4,3,1⟩ plan0431 3 2 = true := by decide +kernel
theorem block0431_3_3 : evaluate ⟨9,4,2⟩ ⟨4,3,1⟩ plan0431 3 3 = true := by decide +kernel
theorem block0431_4_8 : evaluate ⟨9,4,2⟩ ⟨4,3,1⟩ plan0431 4 8 = true := by decide +kernel
theorem block0431_4_9 : evaluate ⟨9,4,2⟩ ⟨4,3,1⟩ plan0431 4 9 = true := by decide +kernel
theorem block0431_4_10 : evaluate ⟨9,4,2⟩ ⟨4,3,1⟩ plan0431 4 10 = true := by decide +kernel
theorem block0431_4_11 : evaluate ⟨9,4,2⟩ ⟨4,3,1⟩ plan0431 4 11 = true := by decide +kernel
theorem block0431_4_12 : evaluate ⟨9,4,2⟩ ⟨4,3,1⟩ plan0431 4 12 = true := by decide +kernel
theorem block0431_4_13 : evaluate ⟨9,4,2⟩ ⟨4,3,1⟩ plan0431 4 13 = true := by decide +kernel
theorem block0431_4_14 : evaluate ⟨9,4,2⟩ ⟨4,3,1⟩ plan0431 4 14 = true := by decide +kernel
theorem block0431_4_15 : evaluate ⟨9,4,2⟩ ⟨4,3,1⟩ plan0431 4 15 = true := by decide +kernel
theorem block0497_2_0 : evaluate ⟨9,4,2⟩ ⟨6,2,2⟩ plan0497 2 0 = true := by decide +kernel
theorem block0497_2_1 : evaluate ⟨9,4,2⟩ ⟨6,2,2⟩ plan0497 2 1 = true := by decide +kernel
theorem block0497_3_4 : evaluate ⟨9,4,2⟩ ⟨6,2,2⟩ plan0497 3 4 = true := by decide +kernel
theorem block0497_3_5 : evaluate ⟨9,4,2⟩ ⟨6,2,2⟩ plan0497 3 5 = true := by decide +kernel
theorem block0497_3_6 : evaluate ⟨9,4,2⟩ ⟨6,2,2⟩ plan0497 3 6 = true := by decide +kernel
theorem block0497_3_7 : evaluate ⟨9,4,2⟩ ⟨6,2,2⟩ plan0497 3 7 = true := by decide +kernel
theorem block0510_4_0 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 4 0 = true := by decide +kernel
theorem block0510_4_1 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 4 1 = true := by decide +kernel

end Diffraction.Enumeration.Checks
