import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 6, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0243_6_57 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 6 57 = true := by decide +kernel
theorem block0243_5_29 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 5 29 = true := by decide +kernel
theorem block0243_5_30 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 5 30 = true := by decide +kernel
theorem block0243_5_31 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 5 31 = true := by decide +kernel
theorem block0406_0_0 : evaluate ⟨6,6,2⟩ ⟨6,3,2⟩ plan0406 0 0 = true := by decide +kernel
theorem block0426_3_0 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 3 0 = true := by decide +kernel
theorem block0426_4_2 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 2 = true := by decide +kernel
theorem block0426_4_3 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 3 = true := by decide +kernel
theorem block0426_4_4 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 4 = true := by decide +kernel
theorem block0426_4_5 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 5 = true := by decide +kernel
theorem block0426_4_6 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 6 = true := by decide +kernel
theorem block0426_4_7 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 7 = true := by decide +kernel
theorem block0426_4_8 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 8 = true := by decide +kernel
theorem block0426_4_9 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 9 = true := by decide +kernel
theorem block0426_4_10 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 10 = true := by decide +kernel
theorem block0426_4_11 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 11 = true := by decide +kernel
theorem block0426_4_12 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 12 = true := by decide +kernel
theorem block0426_4_13 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 13 = true := by decide +kernel
theorem block0426_4_14 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 14 = true := by decide +kernel
theorem block0426_4_15 : evaluate ⟨6,6,2⟩ ⟨4,4,2⟩ plan0426 4 15 = true := by decide +kernel
theorem block0429_6_0 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 6 0 = true := by decide +kernel
theorem block0429_7_2 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 7 2 = true := by decide +kernel
theorem block0429_10_24 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 10 24 = true := by decide +kernel
theorem block0429_10_25 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 10 25 = true := by decide +kernel
theorem block0429_9_13 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 9 13 = true := by decide +kernel
theorem block0429_8_7 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 8 7 = true := by decide +kernel

end Diffraction.Enumeration.Checks
