import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0073_1_0 : evaluate ⟨8,4,2⟩ ⟨4,1,1⟩ plan0073 1 0 = true := by decide +kernel
theorem block0073_3_4 : evaluate ⟨8,4,2⟩ ⟨4,1,1⟩ plan0073 3 4 = true := by decide +kernel
theorem block0073_6_40 : evaluate ⟨8,4,2⟩ ⟨4,1,1⟩ plan0073 6 40 = true := by decide +kernel
theorem block0073_6_41 : evaluate ⟨8,4,2⟩ ⟨4,1,1⟩ plan0073 6 41 = true := by decide +kernel
theorem block0073_5_21 : evaluate ⟨8,4,2⟩ ⟨4,1,1⟩ plan0073 5 21 = true := by decide +kernel
theorem block0073_5_22 : evaluate ⟨8,4,2⟩ ⟨4,1,1⟩ plan0073 5 22 = true := by decide +kernel
theorem block0073_5_23 : evaluate ⟨8,4,2⟩ ⟨4,1,1⟩ plan0073 5 23 = true := by decide +kernel
theorem block0073_6_48 : evaluate ⟨8,4,2⟩ ⟨4,1,1⟩ plan0073 6 48 = true := by decide +kernel
theorem block0073_6_49 : evaluate ⟨8,4,2⟩ ⟨4,1,1⟩ plan0073 6 49 = true := by decide +kernel
theorem block0073_5_25 : evaluate ⟨8,4,2⟩ ⟨4,1,1⟩ plan0073 5 25 = true := by decide +kernel
theorem block0073_5_26 : evaluate ⟨8,4,2⟩ ⟨4,1,1⟩ plan0073 5 26 = true := by decide +kernel
theorem block0073_5_27 : evaluate ⟨8,4,2⟩ ⟨4,1,1⟩ plan0073 5 27 = true := by decide +kernel
theorem block0073_3_7 : evaluate ⟨8,4,2⟩ ⟨4,1,1⟩ plan0073 3 7 = true := by decide +kernel
theorem block0100_1_0 : evaluate ⟨8,4,2⟩ ⟨7,3,2⟩ plan0100 1 0 = true := by decide +kernel
theorem block0100_2_2 : evaluate ⟨8,4,2⟩ ⟨7,3,2⟩ plan0100 2 2 = true := by decide +kernel
theorem block0100_2_3 : evaluate ⟨8,4,2⟩ ⟨7,3,2⟩ plan0100 2 3 = true := by decide +kernel
theorem block0104_3_0 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 3 0 = true := by decide +kernel
theorem block0104_4_2 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 4 2 = true := by decide +kernel
theorem block0104_6_12 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 6 12 = true := by decide +kernel
theorem block0104_6_13 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 6 13 = true := by decide +kernel
theorem block0104_6_14 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 6 14 = true := by decide +kernel
theorem block0104_6_15 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 6 15 = true := by decide +kernel
theorem block0104_3_2 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 3 2 = true := by decide +kernel
theorem block0104_6_24 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 6 24 = true := by decide +kernel
theorem block0104_6_25 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 6 25 = true := by decide +kernel
theorem block0104_6_26 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 6 26 = true := by decide +kernel
theorem block0104_7_54 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 7 54 = true := by decide +kernel

end Diffraction.Enumeration.Checks
