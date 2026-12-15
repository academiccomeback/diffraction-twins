import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 4, 4). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0600_0_0 : evaluate ⟨4,4,4⟩ ⟨4,3,3⟩ plan0600 0 0 = true := by decide +kernel
theorem block0989_0_0 : evaluate ⟨4,4,4⟩ ⟨3,3,4⟩ plan0989 0 0 = true := by decide +kernel
theorem block0990_0_0 : evaluate ⟨4,4,4⟩ ⟨3,4,3⟩ plan0990 0 0 = true := by decide +kernel
theorem block1008_0_0 : evaluate ⟨4,4,4⟩ ⟨3,1,2⟩ plan1008 0 0 = true := by decide +kernel
theorem block1009_0_0 : evaluate ⟨4,4,4⟩ ⟨3,2,1⟩ plan1009 0 0 = true := by decide +kernel
theorem block1118_4_0 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 4 0 = true := by decide +kernel
theorem block1118_4_1 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 4 1 = true := by decide +kernel
theorem block1118_4_2 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 4 2 = true := by decide +kernel
theorem block1118_4_3 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 4 3 = true := by decide +kernel
theorem block1118_4_4 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 4 4 = true := by decide +kernel
theorem block1118_4_5 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 4 5 = true := by decide +kernel
theorem block1118_5_12 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 12 = true := by decide +kernel
theorem block1118_5_13 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 13 = true := by decide +kernel
theorem block1118_5_14 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 14 = true := by decide +kernel
theorem block1118_5_15 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 15 = true := by decide +kernel
theorem block1118_4_8 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 4 8 = true := by decide +kernel
theorem block1118_5_18 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 18 = true := by decide +kernel
theorem block1118_5_19 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 19 = true := by decide +kernel
theorem block1118_4_10 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 4 10 = true := by decide +kernel
theorem block1118_5_22 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 22 = true := by decide +kernel
theorem block1118_5_23 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 23 = true := by decide +kernel
theorem block1118_4_12 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 4 12 = true := by decide +kernel
theorem block1118_5_26 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 26 = true := by decide +kernel
theorem block1118_5_27 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 27 = true := by decide +kernel
theorem block1118_5_28 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 28 = true := by decide +kernel

end Diffraction.Enumeration.Checks
