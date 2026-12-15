import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0873_2_1 : evaluate ⟨8,6,1⟩ ⟨5,4,1⟩ plan0873 2 1 = true := by decide +kernel
theorem block0873_2_2 : evaluate ⟨8,6,1⟩ ⟨5,4,1⟩ plan0873 2 2 = true := by decide +kernel
theorem block0873_2_3 : evaluate ⟨8,6,1⟩ ⟨5,4,1⟩ plan0873 2 3 = true := by decide +kernel
theorem block0874_0_0 : evaluate ⟨8,6,1⟩ ⟨5,5,1⟩ plan0874 0 0 = true := by decide +kernel
theorem block1020_0_0 : evaluate ⟨8,6,1⟩ ⟨5,6,1⟩ plan1020 0 0 = true := by decide +kernel
theorem block1030_0_0 : evaluate ⟨8,6,1⟩ ⟨5,1,1⟩ plan1030 0 0 = true := by decide +kernel
theorem block1054_2_0 : evaluate ⟨8,6,1⟩ ⟨4,4,1⟩ plan1054 2 0 = true := by decide +kernel
theorem block1054_2_1 : evaluate ⟨8,6,1⟩ ⟨4,4,1⟩ plan1054 2 1 = true := by decide +kernel
theorem block1054_2_2 : evaluate ⟨8,6,1⟩ ⟨4,4,1⟩ plan1054 2 2 = true := by decide +kernel
theorem block1054_2_3 : evaluate ⟨8,6,1⟩ ⟨4,4,1⟩ plan1054 2 3 = true := by decide +kernel
theorem block1055_0_0 : evaluate ⟨8,6,1⟩ ⟨6,3,1⟩ plan1055 0 0 = true := by decide +kernel
theorem block1152_0_0 : evaluate ⟨8,6,1⟩ ⟨3,4,1⟩ plan1152 0 0 = true := by decide +kernel
theorem block1153_0_0 : evaluate ⟨8,6,1⟩ ⟨7,3,1⟩ plan1153 0 0 = true := by decide +kernel
theorem block1288_0_0 : evaluate ⟨8,6,1⟩ ⟨4,5,1⟩ plan1288 0 0 = true := by decide +kernel
theorem block1289_0_0 : evaluate ⟨8,6,1⟩ ⟨6,2,1⟩ plan1289 0 0 = true := by decide +kernel
theorem block1343_0_0 : evaluate ⟨8,6,1⟩ ⟨8,3,1⟩ plan1343 0 0 = true := by decide +kernel
theorem block1616_0_0 : evaluate ⟨8,6,1⟩ ⟨4,6,1⟩ plan1616 0 0 = true := by decide +kernel
theorem block1624_0_0 : evaluate ⟨8,6,1⟩ ⟨6,1,1⟩ plan1624 0 0 = true := by decide +kernel
theorem block1658_0_0 : evaluate ⟨8,6,1⟩ ⟨3,5,1⟩ plan1658 0 0 = true := by decide +kernel
theorem block1659_0_0 : evaluate ⟨8,6,1⟩ ⟨7,2,1⟩ plan1659 0 0 = true := by decide +kernel
theorem block2091_0_0 : evaluate ⟨8,6,1⟩ ⟨8,2,1⟩ plan2091 0 0 = true := by decide +kernel
theorem block2211_0_0 : evaluate ⟨8,6,1⟩ ⟨3,6,1⟩ plan2211 0 0 = true := by decide +kernel
theorem block2224_0_0 : evaluate ⟨8,6,1⟩ ⟨7,1,1⟩ plan2224 0 0 = true := by decide +kernel
theorem block2530_0_0 : evaluate ⟨8,6,1⟩ ⟨8,1,1⟩ plan2530 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
