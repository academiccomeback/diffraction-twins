import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 8, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0402_0_0 : evaluate ⟨4,8,2⟩ ⟨4,5,2⟩ plan0402 0 0 = true := by decide +kernel
theorem block0494_0_0 : evaluate ⟨4,8,2⟩ ⟨3,7,2⟩ plan0494 0 0 = true := by decide +kernel
theorem block0537_0_0 : evaluate ⟨4,8,2⟩ ⟨3,2,1⟩ plan0537 0 0 = true := by decide +kernel
theorem block0677_0_0 : evaluate ⟨4,8,2⟩ ⟨3,6,2⟩ plan0677 0 0 = true := by decide +kernel
theorem block0720_0_0 : evaluate ⟨4,8,2⟩ ⟨3,3,1⟩ plan0720 0 0 = true := by decide +kernel
theorem block0822_0_0 : evaluate ⟨4,8,2⟩ ⟨4,4,2⟩ plan0822 0 0 = true := by decide +kernel
theorem block0912_0_0 : evaluate ⟨4,8,2⟩ ⟨3,5,2⟩ plan0912 0 0 = true := by decide +kernel
theorem block0950_2_0 : evaluate ⟨4,8,2⟩ ⟨3,4,1⟩ plan0950 2 0 = true := by decide +kernel
theorem block0950_2_1 : evaluate ⟨4,8,2⟩ ⟨3,4,1⟩ plan0950 2 1 = true := by decide +kernel
theorem block0950_1_1 : evaluate ⟨4,8,2⟩ ⟨3,4,1⟩ plan0950 1 1 = true := by decide +kernel
theorem block1181_0_0 : evaluate ⟨4,8,2⟩ ⟨3,4,2⟩ plan1181 0 0 = true := by decide +kernel
theorem block1204_0_0 : evaluate ⟨4,8,2⟩ ⟨3,5,1⟩ plan1204 0 0 = true := by decide +kernel
theorem block1320_0_0 : evaluate ⟨4,8,2⟩ ⟨4,7,1⟩ plan1320 0 0 = true := by decide +kernel
theorem block1418_0_0 : evaluate ⟨4,8,2⟩ ⟨3,3,2⟩ plan1418 0 0 = true := by decide +kernel
theorem block1434_0_0 : evaluate ⟨4,8,2⟩ ⟨3,6,1⟩ plan1434 0 0 = true := by decide +kernel
theorem block1518_0_0 : evaluate ⟨4,8,2⟩ ⟨4,6,1⟩ plan1518 0 0 = true := by decide +kernel
theorem block1542_0_0 : evaluate ⟨4,8,2⟩ ⟨4,3,2⟩ plan1542 0 0 = true := by decide +kernel
theorem block1597_0_0 : evaluate ⟨4,8,2⟩ ⟨4,5,1⟩ plan1597 0 0 = true := by decide +kernel
theorem block1674_0_0 : evaluate ⟨4,8,2⟩ ⟨3,2,2⟩ plan1674 0 0 = true := by decide +kernel
theorem block1680_0_0 : evaluate ⟨4,8,2⟩ ⟨3,7,1⟩ plan1680 0 0 = true := by decide +kernel
theorem block1718_0_0 : evaluate ⟨4,8,2⟩ ⟨4,4,1⟩ plan1718 0 0 = true := by decide +kernel
theorem block1825_0_0 : evaluate ⟨4,8,2⟩ ⟨4,3,1⟩ plan1825 0 0 = true := by decide +kernel
theorem block1967_0_0 : evaluate ⟨4,8,2⟩ ⟨4,2,1⟩ plan1967 0 0 = true := by decide +kernel
theorem block2028_0_0 : evaluate ⟨4,8,2⟩ ⟨3,8,1⟩ plan2028 0 0 = true := by decide +kernel
theorem block2031_0_0 : evaluate ⟨4,8,2⟩ ⟨3,1,2⟩ plan2031 0 0 = true := by decide +kernel
theorem block2076_0_0 : evaluate ⟨4,8,2⟩ ⟨4,2,2⟩ plan2076 0 0 = true := by decide +kernel
theorem block2097_0_0 : evaluate ⟨4,8,2⟩ ⟨4,1,1⟩ plan2097 0 0 = true := by decide +kernel
theorem block2491_0_0 : evaluate ⟨4,8,2⟩ ⟨4,1,2⟩ plan2491 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
