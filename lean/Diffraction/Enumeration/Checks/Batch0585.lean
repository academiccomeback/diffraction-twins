import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (12, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0078_3_6 : evaluate ⟨12,3,2⟩ ⟨4,2,1⟩ plan0078 3 6 = true := by decide +kernel
theorem block0078_3_7 : evaluate ⟨12,3,2⟩ ⟨4,2,1⟩ plan0078 3 7 = true := by decide +kernel
theorem block0086_1_0 : evaluate ⟨12,3,2⟩ ⟨7,3,2⟩ plan0086 1 0 = true := by decide +kernel
theorem block0086_3_4 : evaluate ⟨12,3,2⟩ ⟨7,3,2⟩ plan0086 3 4 = true := by decide +kernel
theorem block0086_3_5 : evaluate ⟨12,3,2⟩ ⟨7,3,2⟩ plan0086 3 5 = true := by decide +kernel
theorem block0086_2_3 : evaluate ⟨12,3,2⟩ ⟨7,3,2⟩ plan0086 2 3 = true := by decide +kernel
theorem block0087_1_0 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 1 0 = true := by decide +kernel
theorem block0087_5_16 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 5 16 = true := by decide +kernel
theorem block0087_6_34 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 6 34 = true := by decide +kernel
theorem block0087_6_35 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 6 35 = true := by decide +kernel
theorem block0087_4_9 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 4 9 = true := by decide +kernel
theorem block0087_6_40 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 6 40 = true := by decide +kernel
theorem block0087_6_41 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 6 41 = true := by decide +kernel
theorem block0087_5_21 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 5 21 = true := by decide +kernel
theorem block0087_4_11 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 4 11 = true := by decide +kernel
theorem block0087_5_24 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 5 24 = true := by decide +kernel
theorem block0087_5_25 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 5 25 = true := by decide +kernel
theorem block0087_4_13 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 4 13 = true := by decide +kernel
theorem block0087_4_14 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 4 14 = true := by decide +kernel
theorem block0087_4_15 : evaluate ⟨12,3,2⟩ ⟨7,1,1⟩ plan0087 4 15 = true := by decide +kernel
theorem block0099_1_0 : evaluate ⟨12,3,2⟩ ⟨9,2,2⟩ plan0099 1 0 = true := by decide +kernel
theorem block0099_1_1 : evaluate ⟨12,3,2⟩ ⟨9,2,2⟩ plan0099 1 1 = true := by decide +kernel
theorem block0102_3_0 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 3 0 = true := by decide +kernel
theorem block0102_3_1 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 3 1 = true := by decide +kernel

end Diffraction.Enumeration.Checks
