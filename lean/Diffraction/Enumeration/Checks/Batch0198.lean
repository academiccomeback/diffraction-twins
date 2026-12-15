import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0104_7_55 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 7 55 = true := by decide +kernel
theorem block0104_4_7 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 4 7 = true := by decide +kernel
theorem block0104_4_8 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 4 8 = true := by decide +kernel
theorem block0104_6_36 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 6 36 = true := by decide +kernel
theorem block0104_6_37 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 6 37 = true := by decide +kernel
theorem block0104_6_38 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 6 38 = true := by decide +kernel
theorem block0104_7_78 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 7 78 = true := by decide +kernel
theorem block0104_7_79 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 7 79 = true := by decide +kernel
theorem block0104_4_10 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 4 10 = true := by decide +kernel
theorem block0104_5_22 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 5 22 = true := by decide +kernel
theorem block0104_5_23 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 5 23 = true := by decide +kernel
theorem block0104_7_96 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 7 96 = true := by decide +kernel
theorem block0104_7_97 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 7 97 = true := by decide +kernel
theorem block0104_6_49 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 6 49 = true := by decide +kernel
theorem block0104_6_50 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 6 50 = true := by decide +kernel
theorem block0104_6_51 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 6 51 = true := by decide +kernel
theorem block0104_4_13 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 4 13 = true := by decide +kernel
theorem block0104_5_28 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 5 28 = true := by decide +kernel
theorem block0104_5_29 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 5 29 = true := by decide +kernel
theorem block0104_4_15 : evaluate ⟨8,4,2⟩ ⟨3,2,1⟩ plan0104 4 15 = true := by decide +kernel
theorem block0225_1_0 : evaluate ⟨8,4,2⟩ ⟨6,3,2⟩ plan0225 1 0 = true := by decide +kernel
theorem block0225_2_2 : evaluate ⟨8,4,2⟩ ⟨6,3,2⟩ plan0225 2 2 = true := by decide +kernel
theorem block0225_2_3 : evaluate ⟨8,4,2⟩ ⟨6,3,2⟩ plan0225 2 3 = true := by decide +kernel
theorem block0245_4_0 : evaluate ⟨8,4,2⟩ ⟨4,2,1⟩ plan0245 4 0 = true := by decide +kernel
theorem block0245_5_2 : evaluate ⟨8,4,2⟩ ⟨4,2,1⟩ plan0245 5 2 = true := by decide +kernel
theorem block0245_5_3 : evaluate ⟨8,4,2⟩ ⟨4,2,1⟩ plan0245 5 3 = true := by decide +kernel
theorem block0245_4_2 : evaluate ⟨8,4,2⟩ ⟨4,2,1⟩ plan0245 4 2 = true := by decide +kernel
theorem block0245_5_6 : evaluate ⟨8,4,2⟩ ⟨4,2,1⟩ plan0245 5 6 = true := by decide +kernel

end Diffraction.Enumeration.Checks
