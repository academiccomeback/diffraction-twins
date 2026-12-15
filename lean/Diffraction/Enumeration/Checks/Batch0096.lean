import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0631_6_45 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 45 = true := by decide +kernel
theorem block0631_5_23 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 5 23 = true := by decide +kernel
theorem block0631_5_24 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 5 24 = true := by decide +kernel
theorem block0631_5_25 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 5 25 = true := by decide +kernel
theorem block0631_7_104 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 104 = true := by decide +kernel
theorem block0631_7_105 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 105 = true := by decide +kernel
theorem block0631_6_53 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 53 = true := by decide +kernel
theorem block0631_5_27 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 5 27 = true := by decide +kernel
theorem block0631_7_112 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 112 = true := by decide +kernel
theorem block0631_7_113 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 113 = true := by decide +kernel
theorem block0631_6_57 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 57 = true := by decide +kernel
theorem block0631_5_29 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 5 29 = true := by decide +kernel
theorem block0631_7_120 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 120 = true := by decide +kernel
theorem block0631_7_121 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 121 = true := by decide +kernel
theorem block0631_6_61 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 61 = true := by decide +kernel
theorem block0631_5_31 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 5 31 = true := by decide +kernel
theorem block0632_3_0 : evaluate ⟨6,9,1⟩ ⟨4,7,1⟩ plan0632 3 0 = true := by decide +kernel
theorem block0632_3_1 : evaluate ⟨6,9,1⟩ ⟨4,7,1⟩ plan0632 3 1 = true := by decide +kernel
theorem block0632_3_2 : evaluate ⟨6,9,1⟩ ⟨4,7,1⟩ plan0632 3 2 = true := by decide +kernel
theorem block0632_4_6 : evaluate ⟨6,9,1⟩ ⟨4,7,1⟩ plan0632 4 6 = true := by decide +kernel
theorem block0632_4_7 : evaluate ⟨6,9,1⟩ ⟨4,7,1⟩ plan0632 4 7 = true := by decide +kernel

end Diffraction.Enumeration.Checks
