import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (13, 4, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0071_0_0 : evaluate ⟨13,4,1⟩ ⟨4,1,1⟩ plan0071 0 0 = true := by decide +kernel
theorem block0119_0_0 : evaluate ⟨13,4,1⟩ ⟨10,4,1⟩ plan0119 0 0 = true := by decide +kernel
theorem block0121_0_0 : evaluate ⟨13,4,1⟩ ⟨5,1,1⟩ plan0121 0 0 = true := by decide +kernel
theorem block0166_0_0 : evaluate ⟨13,4,1⟩ ⟨3,2,1⟩ plan0166 0 0 = true := by decide +kernel
theorem block0167_0_0 : evaluate ⟨13,4,1⟩ ⟨12,3,1⟩ plan0167 0 0 = true := by decide +kernel
theorem block0175_0_0 : evaluate ⟨13,4,1⟩ ⟨9,4,1⟩ plan0175 0 0 = true := by decide +kernel
theorem block0178_0_0 : evaluate ⟨13,4,1⟩ ⟨6,1,1⟩ plan0178 0 0 = true := by decide +kernel
theorem block0190_0_0 : evaluate ⟨13,4,1⟩ ⟨4,2,1⟩ plan0190 0 0 = true := by decide +kernel
theorem block0191_0_0 : evaluate ⟨13,4,1⟩ ⟨11,3,1⟩ plan0191 0 0 = true := by decide +kernel
theorem block0280_0_0 : evaluate ⟨13,4,1⟩ ⟨5,2,1⟩ plan0280 0 0 = true := by decide +kernel
theorem block0281_0_0 : evaluate ⟨13,4,1⟩ ⟨10,3,1⟩ plan0281 0 0 = true := by decide +kernel
theorem block0314_1_0 : evaluate ⟨13,4,1⟩ ⟨6,2,1⟩ plan0314 1 0 = true := by decide +kernel
theorem block0314_1_1 : evaluate ⟨13,4,1⟩ ⟨6,2,1⟩ plan0314 1 1 = true := by decide +kernel
theorem block0315_0_0 : evaluate ⟨13,4,1⟩ ⟨9,3,1⟩ plan0315 0 0 = true := by decide +kernel
theorem block0392_0_0 : evaluate ⟨13,4,1⟩ ⟨8,4,1⟩ plan0392 0 0 = true := by decide +kernel
theorem block0395_0_0 : evaluate ⟨13,4,1⟩ ⟨7,1,1⟩ plan0395 0 0 = true := by decide +kernel
theorem block0424_1_0 : evaluate ⟨13,4,1⟩ ⟨7,2,1⟩ plan0424 1 0 = true := by decide +kernel
theorem block0424_2_2 : evaluate ⟨13,4,1⟩ ⟨7,2,1⟩ plan0424 2 2 = true := by decide +kernel
theorem block0424_3_6 : evaluate ⟨13,4,1⟩ ⟨7,2,1⟩ plan0424 3 6 = true := by decide +kernel
theorem block0424_3_7 : evaluate ⟨13,4,1⟩ ⟨7,2,1⟩ plan0424 3 7 = true := by decide +kernel
theorem block0425_0_0 : evaluate ⟨13,4,1⟩ ⟨8,3,1⟩ plan0425 0 0 = true := by decide +kernel
theorem block0477_0_0 : evaluate ⟨13,4,1⟩ ⟨7,3,1⟩ plan0477 0 0 = true := by decide +kernel
theorem block0478_1_0 : evaluate ⟨13,4,1⟩ ⟨8,2,1⟩ plan0478 1 0 = true := by decide +kernel
theorem block0478_1_1 : evaluate ⟨13,4,1⟩ ⟨8,2,1⟩ plan0478 1 1 = true := by decide +kernel
theorem block0583_0_0 : evaluate ⟨13,4,1⟩ ⟨6,3,1⟩ plan0583 0 0 = true := by decide +kernel
theorem block0584_0_0 : evaluate ⟨13,4,1⟩ ⟨9,2,1⟩ plan0584 0 0 = true := by decide +kernel
theorem block0599_0_0 : evaluate ⟨13,4,1⟩ ⟨7,4,1⟩ plan0599 0 0 = true := by decide +kernel
theorem block0606_0_0 : evaluate ⟨13,4,1⟩ ⟨8,1,1⟩ plan0606 0 0 = true := by decide +kernel
theorem block0660_0_0 : evaluate ⟨13,4,1⟩ ⟨5,3,1⟩ plan0660 0 0 = true := by decide +kernel
theorem block0661_0_0 : evaluate ⟨13,4,1⟩ ⟨10,2,1⟩ plan0661 0 0 = true := by decide +kernel
theorem block0790_0_0 : evaluate ⟨13,4,1⟩ ⟨4,3,1⟩ plan0790 0 0 = true := by decide +kernel
theorem block0791_0_0 : evaluate ⟨13,4,1⟩ ⟨11,2,1⟩ plan0791 0 0 = true := by decide +kernel
theorem block0887_0_0 : evaluate ⟨13,4,1⟩ ⟨3,3,1⟩ plan0887 0 0 = true := by decide +kernel
theorem block0888_0_0 : evaluate ⟨13,4,1⟩ ⟨12,2,1⟩ plan0888 0 0 = true := by decide +kernel
theorem block0987_0_0 : evaluate ⟨13,4,1⟩ ⟨6,4,1⟩ plan0987 0 0 = true := by decide +kernel
theorem block0995_0_0 : evaluate ⟨13,4,1⟩ ⟨9,1,1⟩ plan0995 0 0 = true := by decide +kernel
theorem block1313_0_0 : evaluate ⟨13,4,1⟩ ⟨5,4,1⟩ plan1313 0 0 = true := by decide +kernel
theorem block1317_0_0 : evaluate ⟨13,4,1⟩ ⟨10,1,1⟩ plan1317 0 0 = true := by decide +kernel
theorem block1734_0_0 : evaluate ⟨13,4,1⟩ ⟨4,4,1⟩ plan1734 0 0 = true := by decide +kernel
theorem block1745_0_0 : evaluate ⟨13,4,1⟩ ⟨11,1,1⟩ plan1745 0 0 = true := by decide +kernel
theorem block2052_0_0 : evaluate ⟨13,4,1⟩ ⟨3,4,1⟩ plan2052 0 0 = true := by decide +kernel
theorem block2058_0_0 : evaluate ⟨13,4,1⟩ ⟨12,1,1⟩ plan2058 0 0 = true := by decide +kernel
theorem block2395_0_0 : evaluate ⟨13,4,1⟩ ⟨13,1,1⟩ plan2395 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
