import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 5, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1426_0_0 : evaluate ⟨6,5,2⟩ ⟨4,2,2⟩ plan1426 0 0 = true := by decide +kernel
theorem block1427_2_0 : evaluate ⟨6,5,2⟩ ⟨5,4,1⟩ plan1427 2 0 = true := by decide +kernel
theorem block1427_2_1 : evaluate ⟨6,5,2⟩ ⟨5,4,1⟩ plan1427 2 1 = true := by decide +kernel
theorem block1427_2_2 : evaluate ⟨6,5,2⟩ ⟨5,4,1⟩ plan1427 2 2 = true := by decide +kernel
theorem block1427_2_3 : evaluate ⟨6,5,2⟩ ⟨5,4,1⟩ plan1427 2 3 = true := by decide +kernel
theorem block1440_1_0 : evaluate ⟨6,5,2⟩ ⟨4,4,1⟩ plan1440 1 0 = true := by decide +kernel
theorem block1440_2_2 : evaluate ⟨6,5,2⟩ ⟨4,4,1⟩ plan1440 2 2 = true := by decide +kernel
theorem block1440_2_3 : evaluate ⟨6,5,2⟩ ⟨4,4,1⟩ plan1440 2 3 = true := by decide +kernel
theorem block1441_0_0 : evaluate ⟨6,5,2⟩ ⟨5,2,2⟩ plan1441 0 0 = true := by decide +kernel
theorem block1442_1_0 : evaluate ⟨6,5,2⟩ ⟨5,3,1⟩ plan1442 1 0 = true := by decide +kernel
theorem block1442_1_1 : evaluate ⟨6,5,2⟩ ⟨5,3,1⟩ plan1442 1 1 = true := by decide +kernel
theorem block1464_0_0 : evaluate ⟨6,5,2⟩ ⟨3,4,1⟩ plan1464 0 0 = true := by decide +kernel
theorem block1465_0_0 : evaluate ⟨6,5,2⟩ ⟨5,2,1⟩ plan1465 0 0 = true := by decide +kernel
theorem block1545_0_0 : evaluate ⟨6,5,2⟩ ⟨5,5,1⟩ plan1545 0 0 = true := by decide +kernel
theorem block1557_0_0 : evaluate ⟨6,5,2⟩ ⟨3,1,2⟩ plan1557 0 0 = true := by decide +kernel
theorem block1558_0_0 : evaluate ⟨6,5,2⟩ ⟨6,4,1⟩ plan1558 0 0 = true := by decide +kernel
theorem block1562_0_0 : evaluate ⟨6,5,2⟩ ⟨3,5,2⟩ plan1562 0 0 = true := by decide +kernel
theorem block1563_0_0 : evaluate ⟨6,5,2⟩ ⟨5,1,1⟩ plan1563 0 0 = true := by decide +kernel
theorem block1564_0_0 : evaluate ⟨6,5,2⟩ ⟨6,2,2⟩ plan1564 0 0 = true := by decide +kernel
theorem block1865_0_0 : evaluate ⟨6,5,2⟩ ⟨4,5,1⟩ plan1865 0 0 = true := by decide +kernel
theorem block1871_0_0 : evaluate ⟨6,5,2⟩ ⟨4,1,2⟩ plan1871 0 0 = true := by decide +kernel
theorem block1872_0_0 : evaluate ⟨6,5,2⟩ ⟨6,3,1⟩ plan1872 0 0 = true := by decide +kernel
theorem block2174_0_0 : evaluate ⟨6,5,2⟩ ⟨3,5,1⟩ plan2174 0 0 = true := by decide +kernel
theorem block2193_0_0 : evaluate ⟨6,5,2⟩ ⟨5,1,2⟩ plan2193 0 0 = true := by decide +kernel
theorem block2194_0_0 : evaluate ⟨6,5,2⟩ ⟨6,2,1⟩ plan2194 0 0 = true := by decide +kernel
theorem block2433_0_0 : evaluate ⟨6,5,2⟩ ⟨6,1,1⟩ plan2433 0 0 = true := by decide +kernel
theorem block2434_0_0 : evaluate ⟨6,5,2⟩ ⟨6,1,2⟩ plan2434 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
