import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 6, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0834_5_5 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 5 = true := by decide +kernel
theorem block0834_4_3 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 4 3 = true := by decide +kernel
theorem block0834_5_8 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 8 = true := by decide +kernel
theorem block0834_5_9 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 9 = true := by decide +kernel
theorem block0834_5_10 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 10 = true := by decide +kernel
theorem block0834_5_11 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 11 = true := by decide +kernel
theorem block0834_5_12 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 12 = true := by decide +kernel
theorem block0834_5_13 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 13 = true := by decide +kernel
theorem block0834_4_7 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 4 7 = true := by decide +kernel
theorem block0834_5_16 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 16 = true := by decide +kernel
theorem block0834_5_17 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 17 = true := by decide +kernel
theorem block0834_5_18 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 18 = true := by decide +kernel
theorem block0834_5_19 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 19 = true := by decide +kernel
theorem block0834_5_20 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 20 = true := by decide +kernel
theorem block0834_5_21 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 21 = true := by decide +kernel
theorem block0834_4_11 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 4 11 = true := by decide +kernel
theorem block0834_4_12 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 4 12 = true := by decide +kernel
theorem block0834_4_13 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 4 13 = true := by decide +kernel
theorem block0834_4_14 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 4 14 = true := by decide +kernel
theorem block0834_5_30 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 30 = true := by decide +kernel
theorem block0834_5_31 : evaluate ⟨4,6,3⟩ ⟨3,4,2⟩ plan0834 5 31 = true := by decide +kernel

end Diffraction.Enumeration.Checks
