import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 9, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0927_3_1 : evaluate ⟨4,9,2⟩ ⟨3,6,1⟩ plan0927 3 1 = true := by decide +kernel
theorem block0927_4_4 : evaluate ⟨4,9,2⟩ ⟨3,6,1⟩ plan0927 4 4 = true := by decide +kernel
theorem block0927_4_5 : evaluate ⟨4,9,2⟩ ⟨3,6,1⟩ plan0927 4 5 = true := by decide +kernel
theorem block0927_3_3 : evaluate ⟨4,9,2⟩ ⟨3,6,1⟩ plan0927 3 3 = true := by decide +kernel
theorem block0927_3_4 : evaluate ⟨4,9,2⟩ ⟨3,6,1⟩ plan0927 3 4 = true := by decide +kernel
theorem block0927_3_5 : evaluate ⟨4,9,2⟩ ⟨3,6,1⟩ plan0927 3 5 = true := by decide +kernel
theorem block0927_2_3 : evaluate ⟨4,9,2⟩ ⟨3,6,1⟩ plan0927 2 3 = true := by decide +kernel
theorem block0998_0_0 : evaluate ⟨4,9,2⟩ ⟨4,8,1⟩ plan0998 0 0 = true := by decide +kernel
theorem block1096_0_0 : evaluate ⟨4,9,2⟩ ⟨4,7,1⟩ plan1096 0 0 = true := by decide +kernel
theorem block1179_1_0 : evaluate ⟨4,9,2⟩ ⟨3,3,2⟩ plan1179 1 0 = true := by decide +kernel
theorem block1179_2_2 : evaluate ⟨4,9,2⟩ ⟨3,3,2⟩ plan1179 2 2 = true := by decide +kernel
theorem block1179_2_3 : evaluate ⟨4,9,2⟩ ⟨3,3,2⟩ plan1179 2 3 = true := by decide +kernel
theorem block1189_2_0 : evaluate ⟨4,9,2⟩ ⟨3,7,1⟩ plan1189 2 0 = true := by decide +kernel
theorem block1189_3_2 : evaluate ⟨4,9,2⟩ ⟨3,7,1⟩ plan1189 3 2 = true := by decide +kernel
theorem block1189_3_3 : evaluate ⟨4,9,2⟩ ⟨3,7,1⟩ plan1189 3 3 = true := by decide +kernel
theorem block1189_2_2 : evaluate ⟨4,9,2⟩ ⟨3,7,1⟩ plan1189 2 2 = true := by decide +kernel
theorem block1189_2_3 : evaluate ⟨4,9,2⟩ ⟨3,7,1⟩ plan1189 2 3 = true := by decide +kernel
theorem block1248_0_0 : evaluate ⟨4,9,2⟩ ⟨4,6,1⟩ plan1248 0 0 = true := by decide +kernel
theorem block1308_0_0 : evaluate ⟨4,9,2⟩ ⟨4,5,1⟩ plan1308 0 0 = true := by decide +kernel
theorem block1327_0_0 : evaluate ⟨4,9,2⟩ ⟨4,3,2⟩ plan1327 0 0 = true := by decide +kernel
theorem block1415_1_0 : evaluate ⟨4,9,2⟩ ⟨3,2,2⟩ plan1415 1 0 = true := by decide +kernel
theorem block1415_2_2 : evaluate ⟨4,9,2⟩ ⟨3,2,2⟩ plan1415 2 2 = true := by decide +kernel
theorem block1415_2_3 : evaluate ⟨4,9,2⟩ ⟨3,2,2⟩ plan1415 2 3 = true := by decide +kernel
theorem block1423_2_0 : evaluate ⟨4,9,2⟩ ⟨3,8,1⟩ plan1423 2 0 = true := by decide +kernel
theorem block1423_2_1 : evaluate ⟨4,9,2⟩ ⟨3,8,1⟩ plan1423 2 1 = true := by decide +kernel
theorem block1423_1_1 : evaluate ⟨4,9,2⟩ ⟨3,8,1⟩ plan1423 1 1 = true := by decide +kernel
theorem block1462_0_0 : evaluate ⟨4,9,2⟩ ⟨4,4,1⟩ plan1462 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
