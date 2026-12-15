import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (16, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0500_5_21 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 21 = true := by decide +kernel
theorem block0500_5_22 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 22 = true := by decide +kernel
theorem block0500_5_23 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 23 = true := by decide +kernel
theorem block0500_5_24 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 24 = true := by decide +kernel
theorem block0500_5_25 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 25 = true := by decide +kernel
theorem block0500_5_26 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 26 = true := by decide +kernel
theorem block0500_5_27 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 27 = true := by decide +kernel
theorem block0500_5_28 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 28 = true := by decide +kernel
theorem block0500_5_29 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 29 = true := by decide +kernel
theorem block0500_5_30 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 30 = true := by decide +kernel
theorem block0500_5_31 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 31 = true := by decide +kernel
theorem block0501_4_0 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 4 0 = true := by decide +kernel
theorem block0501_4_1 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 4 1 = true := by decide +kernel
theorem block0501_4_2 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 4 2 = true := by decide +kernel
theorem block0501_4_3 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 4 3 = true := by decide +kernel
theorem block0501_4_4 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 4 4 = true := by decide +kernel
theorem block0501_4_5 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 4 5 = true := by decide +kernel
theorem block0501_4_6 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 4 6 = true := by decide +kernel
theorem block0501_4_7 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 4 7 = true := by decide +kernel

end Diffraction.Enumeration.Checks
