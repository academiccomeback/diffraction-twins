import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0860_5_21 : evaluate ⟨6,9,1⟩ ⟨5,4,1⟩ plan0860 5 21 = true := by decide +kernel
theorem block0860_4_11 : evaluate ⟨6,9,1⟩ ⟨5,4,1⟩ plan0860 4 11 = true := by decide +kernel
theorem block0860_3_6 : evaluate ⟨6,9,1⟩ ⟨5,4,1⟩ plan0860 3 6 = true := by decide +kernel
theorem block0860_4_14 : evaluate ⟨6,9,1⟩ ⟨5,4,1⟩ plan0860 4 14 = true := by decide +kernel
theorem block0860_6_60 : evaluate ⟨6,9,1⟩ ⟨5,4,1⟩ plan0860 6 60 = true := by decide +kernel
theorem block0860_6_61 : evaluate ⟨6,9,1⟩ ⟨5,4,1⟩ plan0860 6 61 = true := by decide +kernel
theorem block0860_6_62 : evaluate ⟨6,9,1⟩ ⟨5,4,1⟩ plan0860 6 62 = true := by decide +kernel
theorem block0860_6_63 : evaluate ⟨6,9,1⟩ ⟨5,4,1⟩ plan0860 6 63 = true := by decide +kernel
theorem block1142_2_0 : evaluate ⟨6,9,1⟩ ⟨3,7,1⟩ plan1142 2 0 = true := by decide +kernel
theorem block1142_2_1 : evaluate ⟨6,9,1⟩ ⟨3,7,1⟩ plan1142 2 1 = true := by decide +kernel
theorem block1142_2_2 : evaluate ⟨6,9,1⟩ ⟨3,7,1⟩ plan1142 2 2 = true := by decide +kernel
theorem block1142_2_3 : evaluate ⟨6,9,1⟩ ⟨3,7,1⟩ plan1142 2 3 = true := by decide +kernel
theorem block1143_0_0 : evaluate ⟨6,9,1⟩ ⟨5,3,1⟩ plan1143 0 0 = true := by decide +kernel
theorem block1274_0_0 : evaluate ⟨6,9,1⟩ ⟨6,4,1⟩ plan1274 0 0 = true := by decide +kernel
theorem block1381_0_0 : evaluate ⟨6,9,1⟩ ⟨3,8,1⟩ plan1381 0 0 = true := by decide +kernel
theorem block1382_0_0 : evaluate ⟨6,9,1⟩ ⟨5,2,1⟩ plan1382 0 0 = true := by decide +kernel
theorem block1774_0_0 : evaluate ⟨6,9,1⟩ ⟨6,3,1⟩ plan1774 0 0 = true := by decide +kernel
theorem block1792_0_0 : evaluate ⟨6,9,1⟩ ⟨3,9,1⟩ plan1792 0 0 = true := by decide +kernel
theorem block1800_0_0 : evaluate ⟨6,9,1⟩ ⟨5,1,1⟩ plan1800 0 0 = true := by decide +kernel
theorem block2195_0_0 : evaluate ⟨6,9,1⟩ ⟨6,2,1⟩ plan2195 0 0 = true := by decide +kernel
theorem block2503_0_0 : evaluate ⟨6,9,1⟩ ⟨6,1,1⟩ plan2503 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
