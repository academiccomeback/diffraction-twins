import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0456_8_253 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 253 = true := by decide +kernel
theorem block0456_8_254 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 254 = true := by decide +kernel
theorem block0456_9_510 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 9 510 = true := by decide +kernel
theorem block0456_9_511 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 9 511 = true := by decide +kernel
theorem block0457_4_0 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 4 0 = true := by decide +kernel
theorem block0457_5_2 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 2 = true := by decide +kernel
theorem block0457_5_3 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 3 = true := by decide +kernel
theorem block0457_5_4 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 4 = true := by decide +kernel
theorem block0457_5_5 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 5 = true := by decide +kernel
theorem block0457_5_6 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 6 = true := by decide +kernel
theorem block0457_5_7 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 7 = true := by decide +kernel
theorem block0457_5_8 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 8 = true := by decide +kernel
theorem block0457_5_9 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 9 = true := by decide +kernel
theorem block0457_5_10 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 10 = true := by decide +kernel
theorem block0457_5_11 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 11 = true := by decide +kernel
theorem block0457_5_12 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 12 = true := by decide +kernel
theorem block0457_5_13 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 13 = true := by decide +kernel
theorem block0457_5_14 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 14 = true := by decide +kernel
theorem block0457_5_15 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 15 = true := by decide +kernel
theorem block0457_5_16 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 16 = true := by decide +kernel
theorem block0457_5_17 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 5 17 = true := by decide +kernel
theorem block0457_6_36 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 6 36 = true := by decide +kernel
theorem block0457_6_37 : evaluate ⟨6,4,3⟩ ⟨5,3,2⟩ plan0457 6 37 = true := by decide +kernel

end Diffraction.Enumeration.Checks
