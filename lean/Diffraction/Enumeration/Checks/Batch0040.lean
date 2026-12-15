import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 8, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1047_2_2 : evaluate ⟨6,8,1⟩ ⟨4,3,1⟩ plan1047 2 2 = true := by decide +kernel
theorem block1047_2_3 : evaluate ⟨6,8,1⟩ ⟨4,3,1⟩ plan1047 2 3 = true := by decide +kernel
theorem block1048_3_0 : evaluate ⟨6,8,1⟩ ⟨4,4,1⟩ plan1048 3 0 = true := by decide +kernel
theorem block1048_3_1 : evaluate ⟨6,8,1⟩ ⟨4,4,1⟩ plan1048 3 1 = true := by decide +kernel
theorem block1048_3_2 : evaluate ⟨6,8,1⟩ ⟨4,4,1⟩ plan1048 3 2 = true := by decide +kernel
theorem block1048_3_3 : evaluate ⟨6,8,1⟩ ⟨4,4,1⟩ plan1048 3 3 = true := by decide +kernel
theorem block1048_3_4 : evaluate ⟨6,8,1⟩ ⟨4,4,1⟩ plan1048 3 4 = true := by decide +kernel
theorem block1048_3_5 : evaluate ⟨6,8,1⟩ ⟨4,4,1⟩ plan1048 3 5 = true := by decide +kernel
theorem block1048_3_6 : evaluate ⟨6,8,1⟩ ⟨4,4,1⟩ plan1048 3 6 = true := by decide +kernel
theorem block1048_3_7 : evaluate ⟨6,8,1⟩ ⟨4,4,1⟩ plan1048 3 7 = true := by decide +kernel
theorem block1049_2_0 : evaluate ⟨6,8,1⟩ ⟨4,5,1⟩ plan1049 2 0 = true := by decide +kernel
theorem block1049_3_2 : evaluate ⟨6,8,1⟩ ⟨4,5,1⟩ plan1049 3 2 = true := by decide +kernel
theorem block1049_4_6 : evaluate ⟨6,8,1⟩ ⟨4,5,1⟩ plan1049 4 6 = true := by decide +kernel
theorem block1049_4_7 : evaluate ⟨6,8,1⟩ ⟨4,5,1⟩ plan1049 4 7 = true := by decide +kernel
theorem block1049_4_8 : evaluate ⟨6,8,1⟩ ⟨4,5,1⟩ plan1049 4 8 = true := by decide +kernel
theorem block1049_4_9 : evaluate ⟨6,8,1⟩ ⟨4,5,1⟩ plan1049 4 9 = true := by decide +kernel
theorem block1049_4_10 : evaluate ⟨6,8,1⟩ ⟨4,5,1⟩ plan1049 4 10 = true := by decide +kernel
theorem block1049_4_11 : evaluate ⟨6,8,1⟩ ⟨4,5,1⟩ plan1049 4 11 = true := by decide +kernel
theorem block1049_3_6 : evaluate ⟨6,8,1⟩ ⟨4,5,1⟩ plan1049 3 6 = true := by decide +kernel
theorem block1049_4_14 : evaluate ⟨6,8,1⟩ ⟨4,5,1⟩ plan1049 4 14 = true := by decide +kernel
theorem block1049_4_15 : evaluate ⟨6,8,1⟩ ⟨4,5,1⟩ plan1049 4 15 = true := by decide +kernel
theorem block1050_2_0 : evaluate ⟨6,8,1⟩ ⟨4,6,1⟩ plan1050 2 0 = true := by decide +kernel
theorem block1050_2_1 : evaluate ⟨6,8,1⟩ ⟨4,6,1⟩ plan1050 2 1 = true := by decide +kernel

end Diffraction.Enumeration.Checks
