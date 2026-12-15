import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0622_8_22 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 22 = true := by decide +kernel
theorem block0622_8_23 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 23 = true := by decide +kernel
theorem block0622_9_48 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 48 = true := by decide +kernel
theorem block0622_9_49 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 49 = true := by decide +kernel
theorem block0622_9_50 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 50 = true := by decide +kernel
theorem block0622_9_51 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 51 = true := by decide +kernel
theorem block0622_9_52 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 52 = true := by decide +kernel
theorem block0622_9_53 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 53 = true := by decide +kernel
theorem block0622_9_54 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 54 = true := by decide +kernel
theorem block0622_9_55 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 55 = true := by decide +kernel
theorem block0622_8_28 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 28 = true := by decide +kernel
theorem block0622_8_29 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 29 = true := by decide +kernel
theorem block0622_8_30 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 30 = true := by decide +kernel
theorem block0622_8_31 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 31 = true := by decide +kernel
theorem block0622_8_32 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 32 = true := by decide +kernel
theorem block0622_8_33 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 33 = true := by decide +kernel
theorem block0622_8_34 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 34 = true := by decide +kernel
theorem block0622_9_70 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 70 = true := by decide +kernel
theorem block0622_9_71 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 71 = true := by decide +kernel
theorem block0622_8_36 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 36 = true := by decide +kernel
theorem block0622_8_37 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 37 = true := by decide +kernel

end Diffraction.Enumeration.Checks
