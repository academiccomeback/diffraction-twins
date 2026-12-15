import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0772_0_0 : evaluate ⟨6,3,3⟩ ⟨4,1,1⟩ plan0772 0 0 = true := by decide +kernel
theorem block0983_0_0 : evaluate ⟨6,3,3⟩ ⟨5,2,3⟩ plan0983 0 0 = true := by decide +kernel
theorem block0984_0_0 : evaluate ⟨6,3,3⟩ ⟨5,3,2⟩ plan0984 0 0 = true := by decide +kernel
theorem block1001_0_0 : evaluate ⟨6,3,3⟩ ⟨3,1,2⟩ plan1001 0 0 = true := by decide +kernel
theorem block1002_0_0 : evaluate ⟨6,3,3⟩ ⟨3,2,1⟩ plan1002 0 0 = true := by decide +kernel
theorem block1367_2_0 : evaluate ⟨6,3,3⟩ ⟨3,2,2⟩ plan1367 2 0 = true := by decide +kernel
theorem block1367_3_2 : evaluate ⟨6,3,3⟩ ⟨3,2,2⟩ plan1367 3 2 = true := by decide +kernel
theorem block1367_3_3 : evaluate ⟨6,3,3⟩ ⟨3,2,2⟩ plan1367 3 3 = true := by decide +kernel
theorem block1367_3_4 : evaluate ⟨6,3,3⟩ ⟨3,2,2⟩ plan1367 3 4 = true := by decide +kernel
theorem block1367_3_5 : evaluate ⟨6,3,3⟩ ⟨3,2,2⟩ plan1367 3 5 = true := by decide +kernel
theorem block1367_3_6 : evaluate ⟨6,3,3⟩ ⟨3,2,2⟩ plan1367 3 6 = true := by decide +kernel
theorem block1367_3_7 : evaluate ⟨6,3,3⟩ ⟨3,2,2⟩ plan1367 3 7 = true := by decide +kernel
theorem block1368_2_0 : evaluate ⟨6,3,3⟩ ⟨4,2,2⟩ plan1368 2 0 = true := by decide +kernel
theorem block1368_2_1 : evaluate ⟨6,3,3⟩ ⟨4,2,2⟩ plan1368 2 1 = true := by decide +kernel
theorem block1368_2_2 : evaluate ⟨6,3,3⟩ ⟨4,2,2⟩ plan1368 2 2 = true := by decide +kernel
theorem block1368_2_3 : evaluate ⟨6,3,3⟩ ⟨4,2,2⟩ plan1368 2 3 = true := by decide +kernel
theorem block1369_0_0 : evaluate ⟨6,3,3⟩ ⟨5,2,2⟩ plan1369 0 0 = true := by decide +kernel
theorem block1498_0_0 : evaluate ⟨6,3,3⟩ ⟨4,2,3⟩ plan1498 0 0 = true := by decide +kernel
theorem block1499_0_0 : evaluate ⟨6,3,3⟩ ⟨4,3,2⟩ plan1499 0 0 = true := by decide +kernel
theorem block1524_0_0 : evaluate ⟨6,3,3⟩ ⟨4,1,2⟩ plan1524 0 0 = true := by decide +kernel
theorem block1525_0_0 : evaluate ⟨6,3,3⟩ ⟨4,2,1⟩ plan1525 0 0 = true := by decide +kernel
theorem block1556_0_0 : evaluate ⟨6,3,3⟩ ⟨6,2,2⟩ plan1556 0 0 = true := by decide +kernel
theorem block1791_0_0 : evaluate ⟨6,3,3⟩ ⟨3,3,3⟩ plan1791 0 0 = true := by decide +kernel
theorem block1799_0_0 : evaluate ⟨6,3,3⟩ ⟨5,1,1⟩ plan1799 0 0 = true := by decide +kernel
theorem block1954_0_0 : evaluate ⟨6,3,3⟩ ⟨3,2,3⟩ plan1954 0 0 = true := by decide +kernel
theorem block1955_0_0 : evaluate ⟨6,3,3⟩ ⟨3,3,2⟩ plan1955 0 0 = true := by decide +kernel
theorem block1983_0_0 : evaluate ⟨6,3,3⟩ ⟨5,1,2⟩ plan1983 0 0 = true := by decide +kernel
theorem block1984_0_0 : evaluate ⟨6,3,3⟩ ⟨5,2,1⟩ plan1984 0 0 = true := by decide +kernel
theorem block2161_0_0 : evaluate ⟨6,3,3⟩ ⟨4,1,3⟩ plan2161 0 0 = true := by decide +kernel
theorem block2162_0_0 : evaluate ⟨6,3,3⟩ ⟨4,3,1⟩ plan2162 0 0 = true := by decide +kernel
theorem block2172_0_0 : evaluate ⟨6,3,3⟩ ⟨5,1,3⟩ plan2172 0 0 = true := by decide +kernel
theorem block2173_0_0 : evaluate ⟨6,3,3⟩ ⟨5,3,1⟩ plan2173 0 0 = true := by decide +kernel
theorem block2189_0_0 : evaluate ⟨6,3,3⟩ ⟨3,1,3⟩ plan2189 0 0 = true := by decide +kernel
theorem block2190_0_0 : evaluate ⟨6,3,3⟩ ⟨3,3,1⟩ plan2190 0 0 = true := by decide +kernel
theorem block2362_0_0 : evaluate ⟨6,3,3⟩ ⟨6,1,2⟩ plan2362 0 0 = true := by decide +kernel
theorem block2363_0_0 : evaluate ⟨6,3,3⟩ ⟨6,2,1⟩ plan2363 0 0 = true := by decide +kernel
theorem block2500_0_0 : evaluate ⟨6,3,3⟩ ⟨6,1,1⟩ plan2500 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
