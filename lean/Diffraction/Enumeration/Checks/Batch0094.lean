import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0630_6_61 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 6 61 = true := by decide +kernel
theorem block0630_6_62 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 6 62 = true := by decide +kernel
theorem block0630_6_63 : evaluate ⟨6,9,1⟩ ⟨4,5,1⟩ plan0630 6 63 = true := by decide +kernel
theorem block0631_4_0 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 4 0 = true := by decide +kernel
theorem block0631_6_4 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 4 = true := by decide +kernel
theorem block0631_6_5 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 5 = true := by decide +kernel
theorem block0631_5_3 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 5 3 = true := by decide +kernel
theorem block0631_6_8 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 8 = true := by decide +kernel
theorem block0631_6_9 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 9 = true := by decide +kernel
theorem block0631_5_5 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 5 5 = true := by decide +kernel
theorem block0631_5_6 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 5 6 = true := by decide +kernel
theorem block0631_5_7 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 5 7 = true := by decide +kernel
theorem block0631_6_16 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 16 = true := by decide +kernel
theorem block0631_6_17 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 17 = true := by decide +kernel
theorem block0631_5_9 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 5 9 = true := by decide +kernel
theorem block0631_7_40 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 40 = true := by decide +kernel
theorem block0631_7_41 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 41 = true := by decide +kernel
theorem block0631_6_21 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 21 = true := by decide +kernel
theorem block0631_6_22 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 22 = true := by decide +kernel
theorem block0631_6_23 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 6 23 = true := by decide +kernel
theorem block0631_7_48 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 48 = true := by decide +kernel
theorem block0631_7_49 : evaluate ⟨6,9,1⟩ ⟨4,6,1⟩ plan0631 7 49 = true := by decide +kernel

end Diffraction.Enumeration.Checks
