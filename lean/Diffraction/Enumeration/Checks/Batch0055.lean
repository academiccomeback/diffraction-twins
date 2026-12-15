import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 7, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0866_5_26 : evaluate ⟨7,7,1⟩ ⟨4,4,1⟩ plan0866 5 26 = true := by decide +kernel
theorem block0866_5_27 : evaluate ⟨7,7,1⟩ ⟨4,4,1⟩ plan0866 5 27 = true := by decide +kernel
theorem block0866_5_28 : evaluate ⟨7,7,1⟩ ⟨4,4,1⟩ plan0866 5 28 = true := by decide +kernel
theorem block0866_5_29 : evaluate ⟨7,7,1⟩ ⟨4,4,1⟩ plan0866 5 29 = true := by decide +kernel
theorem block0866_6_60 : evaluate ⟨7,7,1⟩ ⟨4,4,1⟩ plan0866 6 60 = true := by decide +kernel
theorem block0866_6_61 : evaluate ⟨7,7,1⟩ ⟨4,4,1⟩ plan0866 6 61 = true := by decide +kernel
theorem block0866_5_31 : evaluate ⟨7,7,1⟩ ⟨4,4,1⟩ plan0866 5 31 = true := by decide +kernel
theorem block0867_2_0 : evaluate ⟨7,7,1⟩ ⟨5,4,1⟩ plan0867 2 0 = true := by decide +kernel
theorem block0867_2_1 : evaluate ⟨7,7,1⟩ ⟨5,4,1⟩ plan0867 2 1 = true := by decide +kernel
theorem block0867_2_2 : evaluate ⟨7,7,1⟩ ⟨5,4,1⟩ plan0867 2 2 = true := by decide +kernel
theorem block0867_3_6 : evaluate ⟨7,7,1⟩ ⟨5,4,1⟩ plan0867 3 6 = true := by decide +kernel
theorem block0867_3_7 : evaluate ⟨7,7,1⟩ ⟨5,4,1⟩ plan0867 3 7 = true := by decide +kernel
theorem block0868_0_0 : evaluate ⟨7,7,1⟩ ⟨6,4,1⟩ plan0868 0 0 = true := by decide +kernel
theorem block1027_0_0 : evaluate ⟨7,7,1⟩ ⟨7,4,1⟩ plan1027 0 0 = true := by decide +kernel
theorem block1052_3_0 : evaluate ⟨7,7,1⟩ ⟨4,5,1⟩ plan1052 3 0 = true := by decide +kernel
theorem block1052_3_1 : evaluate ⟨7,7,1⟩ ⟨4,5,1⟩ plan1052 3 1 = true := by decide +kernel
theorem block1052_3_2 : evaluate ⟨7,7,1⟩ ⟨4,5,1⟩ plan1052 3 2 = true := by decide +kernel
theorem block1052_4_6 : evaluate ⟨7,7,1⟩ ⟨4,5,1⟩ plan1052 4 6 = true := by decide +kernel
theorem block1052_4_7 : evaluate ⟨7,7,1⟩ ⟨4,5,1⟩ plan1052 4 7 = true := by decide +kernel
theorem block1052_4_8 : evaluate ⟨7,7,1⟩ ⟨4,5,1⟩ plan1052 4 8 = true := by decide +kernel
theorem block1052_4_9 : evaluate ⟨7,7,1⟩ ⟨4,5,1⟩ plan1052 4 9 = true := by decide +kernel
theorem block1052_4_10 : evaluate ⟨7,7,1⟩ ⟨4,5,1⟩ plan1052 4 10 = true := by decide +kernel

end Diffraction.Enumeration.Checks
