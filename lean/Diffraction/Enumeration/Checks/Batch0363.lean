import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0623_5_0 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 5 0 = true := by decide +kernel
theorem block0623_6_2 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 2 = true := by decide +kernel
theorem block0623_6_3 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 3 = true := by decide +kernel
theorem block0623_6_4 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 4 = true := by decide +kernel
theorem block0623_6_5 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 5 = true := by decide +kernel
theorem block0623_7_12 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 12 = true := by decide +kernel
theorem block0623_7_13 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 13 = true := by decide +kernel
theorem block0623_6_7 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 7 = true := by decide +kernel
theorem block0623_6_8 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 8 = true := by decide +kernel
theorem block0623_7_18 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 18 = true := by decide +kernel
theorem block0623_7_19 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 19 = true := by decide +kernel
theorem block0623_6_10 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 10 = true := by decide +kernel
theorem block0623_6_11 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 11 = true := by decide +kernel
theorem block0623_6_12 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 12 = true := by decide +kernel
theorem block0623_6_13 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 13 = true := by decide +kernel
theorem block0623_6_14 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 14 = true := by decide +kernel
theorem block0623_7_30 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 30 = true := by decide +kernel
theorem block0623_7_31 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 31 = true := by decide +kernel
theorem block0623_6_16 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 16 = true := by decide +kernel
theorem block0623_6_17 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 17 = true := by decide +kernel
theorem block0623_7_36 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 36 = true := by decide +kernel
theorem block0623_7_37 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 37 = true := by decide +kernel
theorem block0623_6_19 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 19 = true := by decide +kernel

end Diffraction.Enumeration.Checks
