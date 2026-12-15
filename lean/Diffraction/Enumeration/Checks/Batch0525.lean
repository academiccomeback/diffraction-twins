import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0149_2_0 : evaluate ⟨9,4,2⟩ ⟨6,3,2⟩ plan0149 2 0 = true := by decide +kernel
theorem block0149_3_2 : evaluate ⟨9,4,2⟩ ⟨6,3,2⟩ plan0149 3 2 = true := by decide +kernel
theorem block0149_3_3 : evaluate ⟨9,4,2⟩ ⟨6,3,2⟩ plan0149 3 3 = true := by decide +kernel
theorem block0149_4_8 : evaluate ⟨9,4,2⟩ ⟨6,3,2⟩ plan0149 4 8 = true := by decide +kernel
theorem block0149_4_9 : evaluate ⟨9,4,2⟩ ⟨6,3,2⟩ plan0149 4 9 = true := by decide +kernel
theorem block0149_3_5 : evaluate ⟨9,4,2⟩ ⟨6,3,2⟩ plan0149 3 5 = true := by decide +kernel
theorem block0149_3_6 : evaluate ⟨9,4,2⟩ ⟨6,3,2⟩ plan0149 3 6 = true := by decide +kernel
theorem block0149_3_7 : evaluate ⟨9,4,2⟩ ⟨6,3,2⟩ plan0149 3 7 = true := by decide +kernel
theorem block0153_5_0 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 5 0 = true := by decide +kernel
theorem block0153_7_4 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 7 4 = true := by decide +kernel
theorem block0153_10_40 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 10 40 = true := by decide +kernel
theorem block0153_10_41 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 10 41 = true := by decide +kernel
theorem block0153_11_84 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 11 84 = true := by decide +kernel
theorem block0153_11_85 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 11 85 = true := by decide +kernel
theorem block0153_10_43 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 10 43 = true := by decide +kernel
theorem block0153_8_11 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 8 11 = true := by decide +kernel
theorem block0153_7_6 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 7 6 = true := by decide +kernel
theorem block0153_7_7 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 7 7 = true := by decide +kernel
theorem block0153_5_2 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 5 2 = true := by decide +kernel
theorem block0153_7_12 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 7 12 = true := by decide +kernel
theorem block0153_7_13 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 7 13 = true := by decide +kernel
theorem block0153_7_14 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 7 14 = true := by decide +kernel
theorem block0153_10_120 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 10 120 = true := by decide +kernel
theorem block0153_10_121 : evaluate ⟨9,4,2⟩ ⟨5,2,1⟩ plan0153 10 121 = true := by decide +kernel

end Diffraction.Enumeration.Checks
