import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 5, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0908_3_1 : evaluate ⟨7,5,2⟩ ⟨4,2,2⟩ plan0908 3 1 = true := by decide +kernel
theorem block0908_3_2 : evaluate ⟨7,5,2⟩ ⟨4,2,2⟩ plan0908 3 2 = true := by decide +kernel
theorem block0908_3_3 : evaluate ⟨7,5,2⟩ ⟨4,2,2⟩ plan0908 3 3 = true := by decide +kernel
theorem block0908_4_8 : evaluate ⟨7,5,2⟩ ⟨4,2,2⟩ plan0908 4 8 = true := by decide +kernel
theorem block0908_4_9 : evaluate ⟨7,5,2⟩ ⟨4,2,2⟩ plan0908 4 9 = true := by decide +kernel
theorem block0908_4_10 : evaluate ⟨7,5,2⟩ ⟨4,2,2⟩ plan0908 4 10 = true := by decide +kernel
theorem block0908_4_11 : evaluate ⟨7,5,2⟩ ⟨4,2,2⟩ plan0908 4 11 = true := by decide +kernel
theorem block0908_4_12 : evaluate ⟨7,5,2⟩ ⟨4,2,2⟩ plan0908 4 12 = true := by decide +kernel
theorem block0908_4_13 : evaluate ⟨7,5,2⟩ ⟨4,2,2⟩ plan0908 4 13 = true := by decide +kernel
theorem block0908_4_14 : evaluate ⟨7,5,2⟩ ⟨4,2,2⟩ plan0908 4 14 = true := by decide +kernel
theorem block0908_4_15 : evaluate ⟨7,5,2⟩ ⟨4,2,2⟩ plan0908 4 15 = true := by decide +kernel
theorem block0909_6_0 : evaluate ⟨7,5,2⟩ ⟨6,4,1⟩ plan0909 6 0 = true := by decide +kernel
theorem block0909_7_2 : evaluate ⟨7,5,2⟩ ⟨6,4,1⟩ plan0909 7 2 = true := by decide +kernel
theorem block0909_7_3 : evaluate ⟨7,5,2⟩ ⟨6,4,1⟩ plan0909 7 3 = true := by decide +kernel
theorem block0909_6_2 : evaluate ⟨7,5,2⟩ ⟨6,4,1⟩ plan0909 6 2 = true := by decide +kernel
theorem block0909_7_6 : evaluate ⟨7,5,2⟩ ⟨6,4,1⟩ plan0909 7 6 = true := by decide +kernel
theorem block0909_7_7 : evaluate ⟨7,5,2⟩ ⟨6,4,1⟩ plan0909 7 7 = true := by decide +kernel
theorem block0909_6_4 : evaluate ⟨7,5,2⟩ ⟨6,4,1⟩ plan0909 6 4 = true := by decide +kernel
theorem block0909_7_10 : evaluate ⟨7,5,2⟩ ⟨6,4,1⟩ plan0909 7 10 = true := by decide +kernel
theorem block0909_7_11 : evaluate ⟨7,5,2⟩ ⟨6,4,1⟩ plan0909 7 11 = true := by decide +kernel
theorem block0909_6_6 : evaluate ⟨7,5,2⟩ ⟨6,4,1⟩ plan0909 6 6 = true := by decide +kernel
theorem block0909_7_14 : evaluate ⟨7,5,2⟩ ⟨6,4,1⟩ plan0909 7 14 = true := by decide +kernel
theorem block0909_7_15 : evaluate ⟨7,5,2⟩ ⟨6,4,1⟩ plan0909 7 15 = true := by decide +kernel

end Diffraction.Enumeration.Checks
