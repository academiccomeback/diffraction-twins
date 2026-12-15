import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0630_7_80 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 7 80 = true := by decide +kernel
theorem block0630_7_81 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 7 81 = true := by decide +kernel
theorem block0630_6_41 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 6 41 = true := by decide +kernel
theorem block0630_6_42 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 6 42 = true := by decide +kernel
theorem block0630_6_43 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 6 43 = true := by decide +kernel
theorem block0630_7_88 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 7 88 = true := by decide +kernel
theorem block0630_7_89 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 7 89 = true := by decide +kernel
theorem block0630_6_45 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 6 45 = true := by decide +kernel
theorem block0630_5_23 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 5 23 = true := by decide +kernel
theorem block0630_5_24 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 5 24 = true := by decide +kernel
theorem block0630_5_25 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 5 25 = true := by decide +kernel
theorem block0630_7_104 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 7 104 = true := by decide +kernel
theorem block0630_7_105 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 7 105 = true := by decide +kernel
theorem block0630_6_53 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 6 53 = true := by decide +kernel
theorem block0630_5_27 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 5 27 = true := by decide +kernel
theorem block0630_7_112 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 7 112 = true := by decide +kernel
theorem block0630_7_113 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 7 113 = true := by decide +kernel
theorem block0630_6_57 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 6 57 = true := by decide +kernel
theorem block0630_5_29 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 5 29 = true := by decide +kernel
theorem block0630_8_240 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 8 240 = true := by decide +kernel
theorem block0630_8_241 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 8 241 = true := by decide +kernel
theorem block0630_7_121 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 7 121 = true := by decide +kernel

end Diffraction.Enumeration.Checks
