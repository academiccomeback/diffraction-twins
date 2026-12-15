import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0622_8_6 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 6 = true := by decide +kernel
theorem block0622_8_7 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 7 = true := by decide +kernel
theorem block0622_8_8 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 8 = true := by decide +kernel
theorem block0622_9_18 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 18 = true := by decide +kernel
theorem block0622_9_19 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 19 = true := by decide +kernel
theorem block0622_9_20 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 20 = true := by decide +kernel
theorem block0622_9_21 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 21 = true := by decide +kernel
theorem block0622_9_22 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 22 = true := by decide +kernel
theorem block0622_9_23 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 23 = true := by decide +kernel
theorem block0622_8_12 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 12 = true := by decide +kernel
theorem block0622_9_26 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 26 = true := by decide +kernel
theorem block0622_9_27 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 27 = true := by decide +kernel
theorem block0622_8_14 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 14 = true := by decide +kernel
theorem block0622_8_15 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 15 = true := by decide +kernel
theorem block0622_8_16 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 16 = true := by decide +kernel
theorem block0622_8_17 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 17 = true := by decide +kernel
theorem block0622_8_18 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 18 = true := by decide +kernel
theorem block0622_8_19 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 19 = true := by decide +kernel
theorem block0622_8_20 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 20 = true := by decide +kernel
theorem block0622_8_21 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 21 = true := by decide +kernel

end Diffraction.Enumeration.Checks
