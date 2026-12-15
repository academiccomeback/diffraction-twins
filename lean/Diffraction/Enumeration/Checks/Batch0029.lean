import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 7, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0855_0_0 : evaluate ⟨6,7,1⟩ ⟨3,2,1⟩ plan0855 0 0 = true := by decide +kernel
theorem block0856_0_0 : evaluate ⟨6,7,1⟩ ⟨5,6,1⟩ plan0856 0 0 = true := by decide +kernel
theorem block1138_0_0 : evaluate ⟨6,7,1⟩ ⟨3,3,1⟩ plan1138 0 0 = true := by decide +kernel
theorem block1139_0_0 : evaluate ⟨6,7,1⟩ ⟨5,5,1⟩ plan1139 0 0 = true := by decide +kernel
theorem block1372_1_0 : evaluate ⟨6,7,1⟩ ⟨3,4,1⟩ plan1372 1 0 = true := by decide +kernel
theorem block1372_2_2 : evaluate ⟨6,7,1⟩ ⟨3,4,1⟩ plan1372 2 2 = true := by decide +kernel
theorem block1372_2_3 : evaluate ⟨6,7,1⟩ ⟨3,4,1⟩ plan1372 2 3 = true := by decide +kernel
theorem block1373_0_0 : evaluate ⟨6,7,1⟩ ⟨4,2,1⟩ plan1373 0 0 = true := by decide +kernel
theorem block1374_0_0 : evaluate ⟨6,7,1⟩ ⟨4,3,1⟩ plan1374 0 0 = true := by decide +kernel
theorem block1375_1_0 : evaluate ⟨6,7,1⟩ ⟨4,4,1⟩ plan1375 1 0 = true := by decide +kernel
theorem block1375_1_1 : evaluate ⟨6,7,1⟩ ⟨4,4,1⟩ plan1375 1 1 = true := by decide +kernel
theorem block1376_0_0 : evaluate ⟨6,7,1⟩ ⟨4,5,1⟩ plan1376 0 0 = true := by decide +kernel
theorem block1377_0_0 : evaluate ⟨6,7,1⟩ ⟨4,6,1⟩ plan1377 0 0 = true := by decide +kernel
theorem block1378_0_0 : evaluate ⟨6,7,1⟩ ⟨5,4,1⟩ plan1378 0 0 = true := by decide +kernel
theorem block1559_0_0 : evaluate ⟨6,7,1⟩ ⟨6,4,1⟩ plan1559 0 0 = true := by decide +kernel
theorem block1565_0_0 : evaluate ⟨6,7,1⟩ ⟨4,1,1⟩ plan1565 0 0 = true := by decide +kernel
theorem block1646_0_0 : evaluate ⟨6,7,1⟩ ⟨3,5,1⟩ plan1646 0 0 = true := by decide +kernel
theorem block1647_0_0 : evaluate ⟨6,7,1⟩ ⟨5,3,1⟩ plan1647 0 0 = true := by decide +kernel
theorem block1908_0_0 : evaluate ⟨6,7,1⟩ ⟨3,6,1⟩ plan1908 0 0 = true := by decide +kernel
theorem block1909_0_0 : evaluate ⟨6,7,1⟩ ⟨5,2,1⟩ plan1909 0 0 = true := by decide +kernel
theorem block2021_0_0 : evaluate ⟨6,7,1⟩ ⟨6,3,1⟩ plan2021 0 0 = true := by decide +kernel
theorem block2226_0_0 : evaluate ⟨6,7,1⟩ ⟨3,7,1⟩ plan2226 0 0 = true := by decide +kernel
theorem block2229_0_0 : evaluate ⟨6,7,1⟩ ⟨5,1,1⟩ plan2229 0 0 = true := by decide +kernel
theorem block2365_0_0 : evaluate ⟨6,7,1⟩ ⟨6,2,1⟩ plan2365 0 0 = true := by decide +kernel
theorem block2581_0_0 : evaluate ⟨6,7,1⟩ ⟨6,1,1⟩ plan2581 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
