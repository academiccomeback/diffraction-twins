import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (16, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0501_5_16 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 16 = true := by decide +kernel
theorem block0501_5_17 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 17 = true := by decide +kernel
theorem block0501_5_18 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 18 = true := by decide +kernel
theorem block0501_5_19 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 19 = true := by decide +kernel
theorem block0501_5_20 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 20 = true := by decide +kernel
theorem block0501_5_21 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 21 = true := by decide +kernel
theorem block0501_5_22 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 22 = true := by decide +kernel
theorem block0501_5_23 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 23 = true := by decide +kernel
theorem block0501_5_24 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 24 = true := by decide +kernel
theorem block0501_5_25 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 25 = true := by decide +kernel
theorem block0501_5_26 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 26 = true := by decide +kernel
theorem block0501_5_27 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 27 = true := by decide +kernel
theorem block0501_5_28 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 28 = true := by decide +kernel
theorem block0501_5_29 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 29 = true := by decide +kernel
theorem block0501_5_30 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 30 = true := by decide +kernel
theorem block0501_5_31 : evaluate ⟨16,2,2⟩ ⟨9,2,1⟩ plan0501 5 31 = true := by decide +kernel
theorem block0502_0_0 : evaluate ⟨16,2,2⟩ ⟨10,1,2⟩ plan0502 0 0 = true := by decide +kernel
theorem block0503_0_0 : evaluate ⟨16,2,2⟩ ⟨10,2,1⟩ plan0503 0 0 = true := by decide +kernel
theorem block0506_3_0 : evaluate ⟨16,2,2⟩ ⟨8,1,2⟩ plan0506 3 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
