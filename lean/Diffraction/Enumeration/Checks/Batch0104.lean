import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0128_2_2 : evaluate ⟨9,6,1⟩ ⟨8,5,1⟩ plan0128 2 2 = true := by decide +kernel
theorem block0128_2_3 : evaluate ⟨9,6,1⟩ ⟨8,5,1⟩ plan0128 2 3 = true := by decide +kernel
theorem block0141_0_0 : evaluate ⟨9,6,1⟩ ⟨4,1,1⟩ plan0141 0 0 = true := by decide +kernel
theorem block0184_4_0 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 4 0 = true := by decide +kernel
theorem block0184_4_1 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 4 1 = true := by decide +kernel
theorem block0184_4_2 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 4 2 = true := by decide +kernel
theorem block0184_4_3 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 4 3 = true := by decide +kernel
theorem block0184_3_2 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 3 2 = true := by decide +kernel
theorem block0184_5_12 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 5 12 = true := by decide +kernel
theorem block0184_5_13 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 5 13 = true := by decide +kernel
theorem block0184_4_7 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 4 7 = true := by decide +kernel
theorem block0184_4_8 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 4 8 = true := by decide +kernel
theorem block0184_5_18 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 5 18 = true := by decide +kernel
theorem block0184_5_19 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 5 19 = true := by decide +kernel
theorem block0184_4_10 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 4 10 = true := by decide +kernel
theorem block0184_4_11 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 4 11 = true := by decide +kernel
theorem block0184_4_12 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 4 12 = true := by decide +kernel
theorem block0184_4_13 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 4 13 = true := by decide +kernel
theorem block0184_4_14 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 4 14 = true := by decide +kernel
theorem block0184_5_30 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 5 30 = true := by decide +kernel
theorem block0184_5_31 : evaluate ⟨9,6,1⟩ ⟨4,2,1⟩ plan0184 5 31 = true := by decide +kernel
theorem block0185_2_0 : evaluate ⟨9,6,1⟩ ⟨7,5,1⟩ plan0185 2 0 = true := by decide +kernel
theorem block0185_3_2 : evaluate ⟨9,6,1⟩ ⟨7,5,1⟩ plan0185 3 2 = true := by decide +kernel
theorem block0185_4_6 : evaluate ⟨9,6,1⟩ ⟨7,5,1⟩ plan0185 4 6 = true := by decide +kernel
theorem block0185_4_7 : evaluate ⟨9,6,1⟩ ⟨7,5,1⟩ plan0185 4 7 = true := by decide +kernel

end Diffraction.Enumeration.Checks
