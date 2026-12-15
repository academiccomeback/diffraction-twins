import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 5, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0223_1_0 : evaluate ⟨6,5,2⟩ ⟨5,4,2⟩ plan0223 1 0 = true := by decide +kernel
theorem block0223_1_1 : evaluate ⟨6,5,2⟩ ⟨5,4,2⟩ plan0223 1 1 = true := by decide +kernel
theorem block0251_3_0 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 3 0 = true := by decide +kernel
theorem block0251_4_2 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 4 2 = true := by decide +kernel
theorem block0251_8_48 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 8 48 = true := by decide +kernel
theorem block0251_8_49 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 8 49 = true := by decide +kernel
theorem block0251_7_25 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 25 = true := by decide +kernel
theorem block0251_6_13 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 13 = true := by decide +kernel
theorem block0251_7_28 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 28 = true := by decide +kernel
theorem block0251_7_29 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 29 = true := by decide +kernel
theorem block0251_6_15 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 15 = true := by decide +kernel
theorem block0251_3_2 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 3 2 = true := by decide +kernel
theorem block0251_7_48 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 48 = true := by decide +kernel
theorem block0251_7_49 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 49 = true := by decide +kernel
theorem block0251_6_25 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 25 = true := by decide +kernel
theorem block0251_6_26 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 26 = true := by decide +kernel
theorem block0251_6_27 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 27 = true := by decide +kernel
theorem block0251_4_7 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 4 7 = true := by decide +kernel
theorem block0251_4_8 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 4 8 = true := by decide +kernel
theorem block0251_7_72 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 72 = true := by decide +kernel
theorem block0251_7_73 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 73 = true := by decide +kernel
theorem block0251_6_37 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 37 = true := by decide +kernel
theorem block0251_6_38 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 38 = true := by decide +kernel
theorem block0251_6_39 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 39 = true := by decide +kernel

end Diffraction.Enumeration.Checks
