import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 5, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0918_6_60 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 60 = true := by decide +kernel
theorem block0918_6_61 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 61 = true := by decide +kernel
theorem block0918_6_62 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 62 = true := by decide +kernel
theorem block0918_6_63 : evaluate ⟨7,5,2⟩ ⟨5,4,1⟩ plan0918 6 63 = true := by decide +kernel
theorem block0931_3_0 : evaluate ⟨7,5,2⟩ ⟨4,4,1⟩ plan0931 3 0 = true := by decide +kernel
theorem block0931_3_1 : evaluate ⟨7,5,2⟩ ⟨4,4,1⟩ plan0931 3 1 = true := by decide +kernel
theorem block0931_3_2 : evaluate ⟨7,5,2⟩ ⟨4,4,1⟩ plan0931 3 2 = true := by decide +kernel
theorem block0931_3_3 : evaluate ⟨7,5,2⟩ ⟨4,4,1⟩ plan0931 3 3 = true := by decide +kernel
theorem block0931_4_8 : evaluate ⟨7,5,2⟩ ⟨4,4,1⟩ plan0931 4 8 = true := by decide +kernel
theorem block0931_4_9 : evaluate ⟨7,5,2⟩ ⟨4,4,1⟩ plan0931 4 9 = true := by decide +kernel
theorem block0931_4_10 : evaluate ⟨7,5,2⟩ ⟨4,4,1⟩ plan0931 4 10 = true := by decide +kernel
theorem block0931_4_11 : evaluate ⟨7,5,2⟩ ⟨4,4,1⟩ plan0931 4 11 = true := by decide +kernel
theorem block0931_4_12 : evaluate ⟨7,5,2⟩ ⟨4,4,1⟩ plan0931 4 12 = true := by decide +kernel
theorem block0931_4_13 : evaluate ⟨7,5,2⟩ ⟨4,4,1⟩ plan0931 4 13 = true := by decide +kernel
theorem block0931_4_14 : evaluate ⟨7,5,2⟩ ⟨4,4,1⟩ plan0931 4 14 = true := by decide +kernel
theorem block0931_4_15 : evaluate ⟨7,5,2⟩ ⟨4,4,1⟩ plan0931 4 15 = true := by decide +kernel
theorem block0932_0_0 : evaluate ⟨7,5,2⟩ ⟨6,2,2⟩ plan0932 0 0 = true := by decide +kernel
theorem block0952_1_0 : evaluate ⟨7,5,2⟩ ⟨3,4,1⟩ plan0952 1 0 = true := by decide +kernel
theorem block0952_1_1 : evaluate ⟨7,5,2⟩ ⟨3,4,1⟩ plan0952 1 1 = true := by decide +kernel
theorem block1026_0_0 : evaluate ⟨7,5,2⟩ ⟨7,4,1⟩ plan1026 0 0 = true := by decide +kernel
theorem block1039_0_0 : evaluate ⟨7,5,2⟩ ⟨7,2,2⟩ plan1039 0 0 = true := by decide +kernel
theorem block1071_3_0 : evaluate ⟨7,5,2⟩ ⟨3,3,2⟩ plan1071 3 0 = true := by decide +kernel
theorem block1071_3_1 : evaluate ⟨7,5,2⟩ ⟨3,3,2⟩ plan1071 3 1 = true := by decide +kernel
theorem block1071_3_2 : evaluate ⟨7,5,2⟩ ⟨3,3,2⟩ plan1071 3 2 = true := by decide +kernel

end Diffraction.Enumeration.Checks
