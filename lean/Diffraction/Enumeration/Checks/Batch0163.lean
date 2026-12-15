import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0451_0_0 : evaluate ⟨8,3,2⟩ ⟨4,1,1⟩ plan0451 0 0 = true := by decide +kernel
theorem block0953_0_0 : evaluate ⟨8,3,2⟩ ⟨7,2,2⟩ plan0953 0 0 = true := by decide +kernel
theorem block0973_0_0 : evaluate ⟨8,3,2⟩ ⟨3,2,1⟩ plan0973 0 0 = true := by decide +kernel
theorem block1019_0_0 : evaluate ⟨8,3,2⟩ ⟨5,3,2⟩ plan1019 0 0 = true := by decide +kernel
theorem block1028_0_0 : evaluate ⟨8,3,2⟩ ⟨5,1,1⟩ plan1028 0 0 = true := by decide +kernel
theorem block1208_0_0 : evaluate ⟨8,3,2⟩ ⟨6,2,2⟩ plan1208 0 0 = true := by decide +kernel
theorem block1233_0_0 : evaluate ⟨8,3,2⟩ ⟨4,2,1⟩ plan1233 0 0 = true := by decide +kernel
theorem block1444_0_0 : evaluate ⟨8,3,2⟩ ⟨5,2,2⟩ plan1444 0 0 = true := by decide +kernel
theorem block1467_0_0 : evaluate ⟨8,3,2⟩ ⟨5,2,1⟩ plan1467 0 0 = true := by decide +kernel
theorem block1615_0_0 : evaluate ⟨8,3,2⟩ ⟨4,3,2⟩ plan1615 0 0 = true := by decide +kernel
theorem block1622_0_0 : evaluate ⟨8,3,2⟩ ⟨6,1,1⟩ plan1622 0 0 = true := by decide +kernel
theorem block1683_0_0 : evaluate ⟨8,3,2⟩ ⟨4,2,2⟩ plan1683 0 0 = true := by decide +kernel
theorem block1699_0_0 : evaluate ⟨8,3,2⟩ ⟨6,2,1⟩ plan1699 0 0 = true := by decide +kernel
theorem block1756_0_0 : evaluate ⟨8,3,2⟩ ⟨7,3,1⟩ plan1756 0 0 = true := by decide +kernel
theorem block1776_0_0 : evaluate ⟨8,3,2⟩ ⟨3,1,2⟩ plan1776 0 0 = true := by decide +kernel
theorem block1851_0_0 : evaluate ⟨8,3,2⟩ ⟨6,3,1⟩ plan1851 0 0 = true := by decide +kernel
theorem block1862_0_0 : evaluate ⟨8,3,2⟩ ⟨4,1,2⟩ plan1862 0 0 = true := by decide +kernel
theorem block1930_0_0 : evaluate ⟨8,3,2⟩ ⟨3,2,2⟩ plan1930 0 0 = true := by decide +kernel
theorem block1940_0_0 : evaluate ⟨8,3,2⟩ ⟨7,2,1⟩ plan1940 0 0 = true := by decide +kernel
theorem block1970_0_0 : evaluate ⟨8,3,2⟩ ⟨5,3,1⟩ plan1970 0 0 = true := by decide +kernel
theorem block1989_0_0 : evaluate ⟨8,3,2⟩ ⟨5,1,2⟩ plan1989 0 0 = true := by decide +kernel
theorem block2049_0_0 : evaluate ⟨8,3,2⟩ ⟨4,3,1⟩ plan2049 0 0 = true := by decide +kernel
theorem block2055_0_0 : evaluate ⟨8,3,2⟩ ⟨6,1,2⟩ plan2055 0 0 = true := by decide +kernel
theorem block2141_0_0 : evaluate ⟨8,3,2⟩ ⟨7,1,2⟩ plan2141 0 0 = true := by decide +kernel
theorem block2164_0_0 : evaluate ⟨8,3,2⟩ ⟨3,3,1⟩ plan2164 0 0 = true := by decide +kernel
theorem block2210_0_0 : evaluate ⟨8,3,2⟩ ⟨3,3,2⟩ plan2210 0 0 = true := by decide +kernel
theorem block2223_0_0 : evaluate ⟨8,3,2⟩ ⟨7,1,1⟩ plan2223 0 0 = true := by decide +kernel
theorem block2230_0_0 : evaluate ⟨8,3,2⟩ ⟨8,2,1⟩ plan2230 0 0 = true := by decide +kernel
theorem block2529_0_0 : evaluate ⟨8,3,2⟩ ⟨8,1,1⟩ plan2529 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
