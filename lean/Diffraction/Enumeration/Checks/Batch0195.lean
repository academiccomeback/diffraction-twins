import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 4, 4). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1118_5_29 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 29 = true := by decide +kernel
theorem block1118_5_30 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 30 = true := by decide +kernel
theorem block1118_5_31 : evaluate ⟨4,4,4⟩ ⟨3,2,2⟩ plan1118 5 31 = true := by decide +kernel
theorem block1119_2_0 : evaluate ⟨4,4,4⟩ ⟨3,3,3⟩ plan1119 2 0 = true := by decide +kernel
theorem block1119_2_1 : evaluate ⟨4,4,4⟩ ⟨3,3,3⟩ plan1119 2 1 = true := by decide +kernel
theorem block1119_2_2 : evaluate ⟨4,4,4⟩ ⟨3,3,3⟩ plan1119 2 2 = true := by decide +kernel
theorem block1119_2_3 : evaluate ⟨4,4,4⟩ ⟨3,3,3⟩ plan1119 2 3 = true := by decide +kernel
theorem block1345_2_0 : evaluate ⟨4,4,4⟩ ⟨3,2,3⟩ plan1345 2 0 = true := by decide +kernel
theorem block1345_2_1 : evaluate ⟨4,4,4⟩ ⟨3,2,3⟩ plan1345 2 1 = true := by decide +kernel
theorem block1345_2_2 : evaluate ⟨4,4,4⟩ ⟨3,2,3⟩ plan1345 2 2 = true := by decide +kernel
theorem block1345_2_3 : evaluate ⟨4,4,4⟩ ⟨3,2,3⟩ plan1345 2 3 = true := by decide +kernel
theorem block1346_2_0 : evaluate ⟨4,4,4⟩ ⟨3,3,2⟩ plan1346 2 0 = true := by decide +kernel
theorem block1346_2_1 : evaluate ⟨4,4,4⟩ ⟨3,3,2⟩ plan1346 2 1 = true := by decide +kernel
theorem block1346_2_2 : evaluate ⟨4,4,4⟩ ⟨3,3,2⟩ plan1346 2 2 = true := by decide +kernel
theorem block1346_2_3 : evaluate ⟨4,4,4⟩ ⟨3,3,2⟩ plan1346 2 3 = true := by decide +kernel
theorem block1514_0_0 : evaluate ⟨4,4,4⟩ ⟨4,2,3⟩ plan1514 0 0 = true := by decide +kernel
theorem block1515_0_0 : evaluate ⟨4,4,4⟩ ⟨4,3,2⟩ plan1515 0 0 = true := by decide +kernel
theorem block1746_0_0 : evaluate ⟨4,4,4⟩ ⟨3,2,4⟩ plan1746 0 0 = true := by decide +kernel
theorem block1747_0_0 : evaluate ⟨4,4,4⟩ ⟨3,4,2⟩ plan1747 0 0 = true := by decide +kernel
theorem block1763_0_0 : evaluate ⟨4,4,4⟩ ⟨3,1,3⟩ plan1763 0 0 = true := by decide +kernel
theorem block1764_0_0 : evaluate ⟨4,4,4⟩ ⟨3,3,1⟩ plan1764 0 0 = true := by decide +kernel
theorem block1836_0_0 : evaluate ⟨4,4,4⟩ ⟨4,2,2⟩ plan1836 0 0 = true := by decide +kernel
theorem block2096_0_0 : evaluate ⟨4,4,4⟩ ⟨4,1,1⟩ plan2096 0 0 = true := by decide +kernel
theorem block2201_0_0 : evaluate ⟨4,4,4⟩ ⟨4,1,2⟩ plan2201 0 0 = true := by decide +kernel
theorem block2202_0_0 : evaluate ⟨4,4,4⟩ ⟨4,2,1⟩ plan2202 0 0 = true := by decide +kernel
theorem block2249_0_0 : evaluate ⟨4,4,4⟩ ⟨4,1,3⟩ plan2249 0 0 = true := by decide +kernel
theorem block2250_0_0 : evaluate ⟨4,4,4⟩ ⟨4,3,1⟩ plan2250 0 0 = true := by decide +kernel
theorem block2333_0_0 : evaluate ⟨4,4,4⟩ ⟨3,1,4⟩ plan2333 0 0 = true := by decide +kernel
theorem block2334_0_0 : evaluate ⟨4,4,4⟩ ⟨3,4,1⟩ plan2334 0 0 = true := by decide +kernel
theorem block2388_0_0 : evaluate ⟨4,4,4⟩ ⟨4,1,4⟩ plan2388 0 0 = true := by decide +kernel
theorem block2389_0_0 : evaluate ⟨4,4,4⟩ ⟨4,4,1⟩ plan2389 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
