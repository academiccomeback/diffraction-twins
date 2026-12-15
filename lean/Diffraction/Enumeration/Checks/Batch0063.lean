import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (17, 3, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0048_0_0 : evaluate ⟨17,3,1⟩ ⟨4,1,1⟩ plan0048 0 0 = true := by decide +kernel
theorem block0066_0_0 : evaluate ⟨17,3,1⟩ ⟨14,3,1⟩ plan0066 0 0 = true := by decide +kernel
theorem block0068_0_0 : evaluate ⟨17,3,1⟩ ⟨5,1,1⟩ plan0068 0 0 = true := by decide +kernel
theorem block0089_0_0 : evaluate ⟨17,3,1⟩ ⟨13,3,1⟩ plan0089 0 0 = true := by decide +kernel
theorem block0091_0_0 : evaluate ⟨17,3,1⟩ ⟨6,1,1⟩ plan0091 0 0 = true := by decide +kernel
theorem block0130_0_0 : evaluate ⟨17,3,1⟩ ⟨12,3,1⟩ plan0130 0 0 = true := by decide +kernel
theorem block0132_0_0 : evaluate ⟨17,3,1⟩ ⟨7,1,1⟩ plan0132 0 0 = true := by decide +kernel
theorem block0168_0_0 : evaluate ⟨17,3,1⟩ ⟨11,3,1⟩ plan0168 0 0 = true := by decide +kernel
theorem block0170_0_0 : evaluate ⟨17,3,1⟩ ⟨8,1,1⟩ plan0170 0 0 = true := by decide +kernel
theorem block0283_0_0 : evaluate ⟨17,3,1⟩ ⟨10,3,1⟩ plan0283 0 0 = true := by decide +kernel
theorem block0285_0_0 : evaluate ⟨17,3,1⟩ ⟨9,1,1⟩ plan0285 0 0 = true := by decide +kernel
theorem block0316_0_0 : evaluate ⟨17,3,1⟩ ⟨3,2,1⟩ plan0316 0 0 = true := by decide +kernel
theorem block0317_0_0 : evaluate ⟨17,3,1⟩ ⟨4,2,1⟩ plan0317 0 0 = true := by decide +kernel
theorem block0318_0_0 : evaluate ⟨17,3,1⟩ ⟨5,2,1⟩ plan0318 0 0 = true := by decide +kernel
theorem block0319_0_0 : evaluate ⟨17,3,1⟩ ⟨6,2,1⟩ plan0319 0 0 = true := by decide +kernel
theorem block0320_0_0 : evaluate ⟨17,3,1⟩ ⟨7,2,1⟩ plan0320 0 0 = true := by decide +kernel
theorem block0321_0_0 : evaluate ⟨17,3,1⟩ ⟨8,2,1⟩ plan0321 0 0 = true := by decide +kernel
theorem block0322_0_0 : evaluate ⟨17,3,1⟩ ⟨9,2,1⟩ plan0322 0 0 = true := by decide +kernel
theorem block0323_0_0 : evaluate ⟨17,3,1⟩ ⟨10,2,1⟩ plan0323 0 0 = true := by decide +kernel
theorem block0324_0_0 : evaluate ⟨17,3,1⟩ ⟨11,2,1⟩ plan0324 0 0 = true := by decide +kernel
theorem block0325_0_0 : evaluate ⟨17,3,1⟩ ⟨12,2,1⟩ plan0325 0 0 = true := by decide +kernel
theorem block0326_0_0 : evaluate ⟨17,3,1⟩ ⟨13,2,1⟩ plan0326 0 0 = true := by decide +kernel
theorem block0327_0_0 : evaluate ⟨17,3,1⟩ ⟨14,2,1⟩ plan0327 0 0 = true := by decide +kernel
theorem block0328_0_0 : evaluate ⟨17,3,1⟩ ⟨15,2,1⟩ plan0328 0 0 = true := by decide +kernel
theorem block0329_0_0 : evaluate ⟨17,3,1⟩ ⟨16,2,1⟩ plan0329 0 0 = true := by decide +kernel
theorem block0434_0_0 : evaluate ⟨17,3,1⟩ ⟨9,3,1⟩ plan0434 0 0 = true := by decide +kernel
theorem block0436_0_0 : evaluate ⟨17,3,1⟩ ⟨10,1,1⟩ plan0436 0 0 = true := by decide +kernel
theorem block0588_0_0 : evaluate ⟨17,3,1⟩ ⟨8,3,1⟩ plan0588 0 0 = true := by decide +kernel
theorem block0591_0_0 : evaluate ⟨17,3,1⟩ ⟨11,1,1⟩ plan0591 0 0 = true := by decide +kernel
theorem block0801_0_0 : evaluate ⟨17,3,1⟩ ⟨7,3,1⟩ plan0801 0 0 = true := by decide +kernel
theorem block0803_0_0 : evaluate ⟨17,3,1⟩ ⟨12,1,1⟩ plan0803 0 0 = true := by decide +kernel
theorem block1084_0_0 : evaluate ⟨17,3,1⟩ ⟨6,3,1⟩ plan1084 0 0 = true := by decide +kernel
theorem block1088_0_0 : evaluate ⟨17,3,1⟩ ⟨13,1,1⟩ plan1088 0 0 = true := by decide +kernel
theorem block1299_0_0 : evaluate ⟨17,3,1⟩ ⟨5,3,1⟩ plan1299 0 0 = true := by decide +kernel
theorem block1304_0_0 : evaluate ⟨17,3,1⟩ ⟨14,1,1⟩ plan1304 0 0 = true := by decide +kernel
theorem block1585_0_0 : evaluate ⟨17,3,1⟩ ⟨4,3,1⟩ plan1585 0 0 = true := by decide +kernel
theorem block1588_0_0 : evaluate ⟨17,3,1⟩ ⟨15,1,1⟩ plan1588 0 0 = true := by decide +kernel
theorem block1820_0_0 : evaluate ⟨17,3,1⟩ ⟨3,3,1⟩ plan1820 0 0 = true := by decide +kernel
theorem block1822_0_0 : evaluate ⟨17,3,1⟩ ⟨16,1,1⟩ plan1822 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
