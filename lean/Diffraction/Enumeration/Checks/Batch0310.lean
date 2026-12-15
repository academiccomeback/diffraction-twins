import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 5, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0918_5_2 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 5 2 = true := by decide +kernel
theorem block0918_6_6 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 6 = true := by decide +kernel
theorem block0918_6_7 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 7 = true := by decide +kernel
theorem block0918_5_4 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 5 4 = true := by decide +kernel
theorem block0918_6_10 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 10 = true := by decide +kernel
theorem block0918_6_11 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 11 = true := by decide +kernel
theorem block0918_5_6 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 5 6 = true := by decide +kernel
theorem block0918_6_14 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 14 = true := by decide +kernel
theorem block0918_6_15 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 15 = true := by decide +kernel
theorem block0918_5_8 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 5 8 = true := by decide +kernel
theorem block0918_6_18 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 18 = true := by decide +kernel
theorem block0918_6_19 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 19 = true := by decide +kernel
theorem block0918_5_10 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 5 10 = true := by decide +kernel
theorem block0918_6_22 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 22 = true := by decide +kernel
theorem block0918_6_23 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 23 = true := by decide +kernel
theorem block0918_5_12 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 5 12 = true := by decide +kernel
theorem block0918_6_26 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 26 = true := by decide +kernel
theorem block0918_6_27 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 27 = true := by decide +kernel
theorem block0918_5_14 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 5 14 = true := by decide +kernel
theorem block0918_6_30 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 30 = true := by decide +kernel
theorem block0918_6_31 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 31 = true := by decide +kernel
theorem block0918_6_32 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 32 = true := by decide +kernel
theorem block0918_6_33 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 33 = true := by decide +kernel
theorem block0918_6_34 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 34 = true := by decide +kernel

end Diffraction.Enumeration.Checks
