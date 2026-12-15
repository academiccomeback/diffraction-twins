import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (10, 5, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0648_4_13 : evaluate ⟨10,5,1⟩ ⟨6,2,1⟩ plan0648 4 13 = true := by decide +kernel
theorem block0648_4_14 : evaluate ⟨10,5,1⟩ ⟨6,2,1⟩ plan0648 4 14 = true := by decide +kernel
theorem block0648_5_30 : evaluate ⟨10,5,1⟩ ⟨6,2,1⟩ plan0648 5 30 = true := by decide +kernel
theorem block0648_5_31 : evaluate ⟨10,5,1⟩ ⟨6,2,1⟩ plan0648 5 31 = true := by decide +kernel
theorem block0649_1_0 : evaluate ⟨10,5,1⟩ ⟨6,3,1⟩ plan0649 1 0 = true := by decide +kernel
theorem block0649_2_2 : evaluate ⟨10,5,1⟩ ⟨6,3,1⟩ plan0649 2 2 = true := by decide +kernel
theorem block0649_2_3 : evaluate ⟨10,5,1⟩ ⟨6,3,1⟩ plan0649 2 3 = true := by decide +kernel
theorem block0650_0_0 : evaluate ⟨10,5,1⟩ ⟨6,4,1⟩ plan0650 0 0 = true := by decide +kernel
theorem block0651_0_0 : evaluate ⟨10,5,1⟩ ⟨7,3,1⟩ plan0651 0 0 = true := by decide +kernel
theorem block0652_0_0 : evaluate ⟨10,5,1⟩ ⟨8,3,1⟩ plan0652 0 0 = true := by decide +kernel
theorem block0653_0_0 : evaluate ⟨10,5,1⟩ ⟨9,3,1⟩ plan0653 0 0 = true := by decide +kernel
theorem block0765_0_0 : evaluate ⟨10,5,1⟩ ⟨6,5,1⟩ plan0765 0 0 = true := by decide +kernel
theorem block0770_0_0 : evaluate ⟨10,5,1⟩ ⟨6,1,1⟩ plan0770 0 0 = true := by decide +kernel
theorem block0879_1_0 : evaluate ⟨10,5,1⟩ ⟨5,4,1⟩ plan0879 1 0 = true := by decide +kernel
theorem block0879_1_1 : evaluate ⟨10,5,1⟩ ⟨5,4,1⟩ plan0879 1 1 = true := by decide +kernel
theorem block0880_0_0 : evaluate ⟨10,5,1⟩ ⟨7,2,1⟩ plan0880 0 0 = true := by decide +kernel
theorem block1158_0_0 : evaluate ⟨10,5,1⟩ ⟨4,4,1⟩ plan1158 0 0 = true := by decide +kernel
theorem block1159_0_0 : evaluate ⟨10,5,1⟩ ⟨8,2,1⟩ plan1159 0 0 = true := by decide +kernel
theorem block1268_0_0 : evaluate ⟨10,5,1⟩ ⟨5,5,1⟩ plan1268 0 0 = true := by decide +kernel
theorem block1276_0_0 : evaluate ⟨10,5,1⟩ ⟨7,1,1⟩ plan1276 0 0 = true := by decide +kernel
theorem block1402_0_0 : evaluate ⟨10,5,1⟩ ⟨3,4,1⟩ plan1402 0 0 = true := by decide +kernel
theorem block1403_0_0 : evaluate ⟨10,5,1⟩ ⟨9,2,1⟩ plan1403 0 0 = true := by decide +kernel
theorem block1760_0_0 : evaluate ⟨10,5,1⟩ ⟨4,5,1⟩ plan1760 0 0 = true := by decide +kernel
theorem block1780_0_0 : evaluate ⟨10,5,1⟩ ⟨8,1,1⟩ plan1780 0 0 = true := by decide +kernel
theorem block1802_0_0 : evaluate ⟨10,5,1⟩ ⟨10,2,1⟩ plan1802 0 0 = true := by decide +kernel
theorem block2179_0_0 : evaluate ⟨10,5,1⟩ ⟨3,5,1⟩ plan2179 0 0 = true := by decide +kernel
theorem block2200_0_0 : evaluate ⟨10,5,1⟩ ⟨9,1,1⟩ plan2200 0 0 = true := by decide +kernel
theorem block2504_0_0 : evaluate ⟨10,5,1⟩ ⟨10,1,1⟩ plan2504 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
