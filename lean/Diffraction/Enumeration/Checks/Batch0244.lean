import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 7, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0522_5_10 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 10 = true := by decide +kernel
theorem block0522_6_22 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 6 22 = true := by decide +kernel
theorem block0522_6_23 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 6 23 = true := by decide +kernel
theorem block0522_6_24 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 6 24 = true := by decide +kernel
theorem block0522_6_25 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 6 25 = true := by decide +kernel
theorem block0522_5_13 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 13 = true := by decide +kernel
theorem block0522_5_14 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 14 = true := by decide +kernel
theorem block0522_6_30 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 6 30 = true := by decide +kernel
theorem block0522_6_31 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 6 31 = true := by decide +kernel
theorem block0522_5_16 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 16 = true := by decide +kernel
theorem block0522_5_17 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 17 = true := by decide +kernel
theorem block0522_5_18 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 18 = true := by decide +kernel
theorem block0522_5_19 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 19 = true := by decide +kernel
theorem block0522_4_10 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 4 10 = true := by decide +kernel
theorem block0522_4_11 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 4 11 = true := by decide +kernel
theorem block0522_5_24 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 24 = true := by decide +kernel
theorem block0522_5_25 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 25 = true := by decide +kernel
theorem block0522_5_26 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 26 = true := by decide +kernel
theorem block0522_5_27 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 27 = true := by decide +kernel
theorem block0522_5_28 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 28 = true := by decide +kernel
theorem block0522_5_29 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 29 = true := by decide +kernel
theorem block0522_5_30 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 30 = true := by decide +kernel
theorem block0522_5_31 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 31 = true := by decide +kernel
theorem block0617_1_0 : evaluate ⟨5,7,2⟩ ⟨4,1,1⟩ plan0617 1 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
