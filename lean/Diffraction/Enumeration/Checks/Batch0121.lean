import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 11, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0571_5_14 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 5 14 = true := by decide +kernel
theorem block0571_5_15 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 5 15 = true := by decide +kernel
theorem block0571_6_32 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 6 32 = true := by decide +kernel
theorem block0571_6_33 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 6 33 = true := by decide +kernel
theorem block0571_5_17 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 5 17 = true := by decide +kernel
theorem block0571_7_72 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 7 72 = true := by decide +kernel
theorem block0571_7_73 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 7 73 = true := by decide +kernel
theorem block0571_6_37 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 6 37 = true := by decide +kernel
theorem block0571_6_38 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 6 38 = true := by decide +kernel
theorem block0571_6_39 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 6 39 = true := by decide +kernel
theorem block0571_7_80 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 7 80 = true := by decide +kernel
theorem block0571_7_81 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 7 81 = true := by decide +kernel
theorem block0571_6_41 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 6 41 = true := by decide +kernel
theorem block0571_5_21 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 5 21 = true := by decide +kernel
theorem block0571_5_22 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 5 22 = true := by decide +kernel
theorem block0571_5_23 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 5 23 = true := by decide +kernel
theorem block0571_4_12 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 4 12 = true := by decide +kernel
theorem block0571_5_26 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 5 26 = true := by decide +kernel
theorem block0571_5_27 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 5 27 = true := by decide +kernel
theorem block0571_5_28 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 5 28 = true := by decide +kernel
theorem block0571_5_29 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 5 29 = true := by decide +kernel
theorem block0571_6_60 : evaluate ⟨5,11,1⟩ ⟨3,5,1⟩ plan0571 6 60 = true := by decide +kernel

end Diffraction.Enumeration.Checks
