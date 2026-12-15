import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0182_5_0 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 5 0 = true := by decide +kernel
theorem block0182_5_1 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 5 1 = true := by decide +kernel
theorem block0182_4_1 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 4 1 = true := by decide +kernel
theorem block0182_4_2 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 4 2 = true := by decide +kernel
theorem block0182_4_3 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 4 3 = true := by decide +kernel
theorem block0182_4_4 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 4 4 = true := by decide +kernel
theorem block0182_4_5 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 4 5 = true := by decide +kernel
theorem block0182_5_12 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 5 12 = true := by decide +kernel
theorem block0182_5_13 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 5 13 = true := by decide +kernel
theorem block0182_4_7 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 4 7 = true := by decide +kernel
theorem block0182_4_8 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 4 8 = true := by decide +kernel
theorem block0182_5_18 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 5 18 = true := by decide +kernel
theorem block0182_6_38 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 6 38 = true := by decide +kernel
theorem block0182_6_39 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 6 39 = true := by decide +kernel
theorem block0182_5_20 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 5 20 = true := by decide +kernel
theorem block0182_5_21 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 5 21 = true := by decide +kernel
theorem block0182_4_11 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 4 11 = true := by decide +kernel
theorem block0182_3_6 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 3 6 = true := by decide +kernel
theorem block0182_4_14 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 4 14 = true := by decide +kernel
theorem block0182_4_15 : evaluate ⟨6,9,1⟩ ⟨3,2,1⟩ plan0182 4 15 = true := by decide +kernel
theorem block0183_2_0 : evaluate ⟨6,9,1⟩ ⟨5,8,1⟩ plan0183 2 0 = true := by decide +kernel
theorem block0183_3_2 : evaluate ⟨6,9,1⟩ ⟨5,8,1⟩ plan0183 3 2 = true := by decide +kernel
theorem block0183_4_6 : evaluate ⟨6,9,1⟩ ⟨5,8,1⟩ plan0183 4 6 = true := by decide +kernel
theorem block0183_7_56 : evaluate ⟨6,9,1⟩ ⟨5,8,1⟩ plan0183 7 56 = true := by decide +kernel
theorem block0183_7_57 : evaluate ⟨6,9,1⟩ ⟨5,8,1⟩ plan0183 7 57 = true := by decide +kernel

end Diffraction.Enumeration.Checks
