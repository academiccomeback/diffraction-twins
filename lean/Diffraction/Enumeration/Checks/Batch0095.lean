import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0631_6_25 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 25 = true := by decide +kernel
theorem block0631_6_26 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 26 = true := by decide +kernel
theorem block0631_6_27 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 27 = true := by decide +kernel
theorem block0631_7_56 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 56 = true := by decide +kernel
theorem block0631_7_57 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 57 = true := by decide +kernel
theorem block0631_6_29 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 29 = true := by decide +kernel
theorem block0631_5_15 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 5 15 = true := by decide +kernel
theorem block0631_6_32 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 32 = true := by decide +kernel
theorem block0631_6_33 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 33 = true := by decide +kernel
theorem block0631_5_17 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 5 17 = true := by decide +kernel
theorem block0631_7_72 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 72 = true := by decide +kernel
theorem block0631_7_73 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 73 = true := by decide +kernel
theorem block0631_6_37 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 37 = true := by decide +kernel
theorem block0631_6_38 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 38 = true := by decide +kernel
theorem block0631_6_39 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 39 = true := by decide +kernel
theorem block0631_7_80 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 80 = true := by decide +kernel
theorem block0631_7_81 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 81 = true := by decide +kernel
theorem block0631_6_41 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 41 = true := by decide +kernel
theorem block0631_6_42 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 42 = true := by decide +kernel
theorem block0631_6_43 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 43 = true := by decide +kernel
theorem block0631_7_88 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 88 = true := by decide +kernel
theorem block0631_7_89 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 89 = true := by decide +kernel

end Diffraction.Enumeration.Checks
