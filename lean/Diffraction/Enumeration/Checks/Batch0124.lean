import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 11, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0620_6_2 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 6 2 = true := by decide +kernel
theorem block0620_6_3 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 6 3 = true := by decide +kernel
theorem block0620_7_8 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 7 8 = true := by decide +kernel
theorem block0620_8_18 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 8 18 = true := by decide +kernel
theorem block0620_8_19 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 8 19 = true := by decide +kernel
theorem block0620_6_5 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 6 5 = true := by decide +kernel
theorem block0620_7_12 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 7 12 = true := by decide +kernel
theorem block0620_8_26 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 8 26 = true := by decide +kernel
theorem block0620_8_27 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 8 27 = true := by decide +kernel
theorem block0620_6_7 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 6 7 = true := by decide +kernel
theorem block0620_7_16 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 7 16 = true := by decide +kernel
theorem block0620_8_34 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 8 34 = true := by decide +kernel
theorem block0620_8_35 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 8 35 = true := by decide +kernel
theorem block0620_7_18 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 7 18 = true := by decide +kernel
theorem block0620_8_38 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 8 38 = true := by decide +kernel
theorem block0620_8_39 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 8 39 = true := by decide +kernel
theorem block0620_6_10 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 6 10 = true := by decide +kernel
theorem block0620_6_11 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 6 11 = true := by decide +kernel
theorem block0620_7_24 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 7 24 = true := by decide +kernel
theorem block0620_8_50 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 8 50 = true := by decide +kernel
theorem block0620_8_51 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 8 51 = true := by decide +kernel
theorem block0620_6_13 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 6 13 = true := by decide +kernel
theorem block0620_5_7 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 5 7 = true := by decide +kernel
theorem block0620_7_32 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 7 32 = true := by decide +kernel
theorem block0620_7_33 : evaluate ⟨5,11,1⟩ ⟨3,6,1⟩ plan0620 7 33 = true := by decide +kernel

end Diffraction.Enumeration.Checks
