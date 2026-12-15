import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0127_3_0 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 3 0 = true := by decide +kernel
theorem block0127_4_2 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 4 2 = true := by decide +kernel
theorem block0127_4_3 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 4 3 = true := by decide +kernel
theorem block0127_3_2 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 3 2 = true := by decide +kernel
theorem block0127_5_12 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 5 12 = true := by decide +kernel
theorem block0127_6_26 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 6 26 = true := by decide +kernel
theorem block0127_6_27 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 6 27 = true := by decide +kernel
theorem block0127_5_14 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 5 14 = true := by decide +kernel
theorem block0127_5_15 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 5 15 = true := by decide +kernel
theorem block0127_4_8 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 4 8 = true := by decide +kernel
theorem block0127_5_18 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 5 18 = true := by decide +kernel
theorem block0127_5_19 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 5 19 = true := by decide +kernel
theorem block0127_4_10 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 4 10 = true := by decide +kernel
theorem block0127_5_22 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 5 22 = true := by decide +kernel
theorem block0127_5_23 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 5 23 = true := by decide +kernel
theorem block0127_4_12 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 4 12 = true := by decide +kernel
theorem block0127_5_26 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 5 26 = true := by decide +kernel
theorem block0127_5_27 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 5 27 = true := by decide +kernel
theorem block0127_5_28 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 5 28 = true := by decide +kernel
theorem block0127_5_29 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 5 29 = true := by decide +kernel
theorem block0127_5_30 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 5 30 = true := by decide +kernel
theorem block0127_7_124 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 7 124 = true := by decide +kernel
theorem block0127_7_125 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 7 125 = true := by decide +kernel
theorem block0127_6_63 : evaluate ⟨9,6,1⟩ ⟨3,2,1⟩ plan0127 6 63 = true := by decide +kernel
theorem block0128_1_0 : evaluate ⟨9,6,1⟩ ⟨8,5,1⟩ plan0128 1 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
