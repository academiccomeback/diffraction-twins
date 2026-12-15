import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 5, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0969_0_0 : evaluate ⟨4,5,3⟩ ⟨3,4,3⟩ plan0969 0 0 = true := by decide +kernel
theorem block0996_0_0 : evaluate ⟨4,5,3⟩ ⟨3,2,1⟩ plan0996 0 0 = true := by decide +kernel
theorem block0997_0_0 : evaluate ⟨4,5,3⟩ ⟨4,4,2⟩ plan0997 0 0 = true := by decide +kernel
theorem block1347_0_0 : evaluate ⟨4,5,3⟩ ⟨3,2,2⟩ plan1347 0 0 = true := by decide +kernel
theorem block1348_1_0 : evaluate ⟨4,5,3⟩ ⟨3,3,2⟩ plan1348 1 0 = true := by decide +kernel
theorem block1348_1_1 : evaluate ⟨4,5,3⟩ ⟨3,3,2⟩ plan1348 1 1 = true := by decide +kernel
theorem block1349_0_0 : evaluate ⟨4,5,3⟩ ⟨3,4,2⟩ plan1349 0 0 = true := by decide +kernel
theorem block1481_0_0 : evaluate ⟨4,5,3⟩ ⟨3,3,3⟩ plan1481 0 0 = true := by decide +kernel
theorem block1516_0_0 : evaluate ⟨4,5,3⟩ ⟨3,3,1⟩ plan1516 0 0 = true := by decide +kernel
theorem block1517_0_0 : evaluate ⟨4,5,3⟩ ⟨4,3,2⟩ plan1517 0 0 = true := by decide +kernel
theorem block1534_0_0 : evaluate ⟨4,5,3⟩ ⟨3,5,2⟩ plan1534 0 0 = true := by decide +kernel
theorem block1555_0_0 : evaluate ⟨4,5,3⟩ ⟨3,1,2⟩ plan1555 0 0 = true := by decide +kernel
theorem block1797_0_0 : evaluate ⟨4,5,3⟩ ⟨4,2,3⟩ plan1797 0 0 = true := by decide +kernel
theorem block1948_0_0 : evaluate ⟨4,5,3⟩ ⟨3,2,3⟩ plan1948 0 0 = true := by decide +kernel
theorem block1978_0_0 : evaluate ⟨4,5,3⟩ ⟨3,4,1⟩ plan1978 0 0 = true := by decide +kernel
theorem block1979_0_0 : evaluate ⟨4,5,3⟩ ⟨4,2,2⟩ plan1979 0 0 = true := by decide +kernel
theorem block2151_0_0 : evaluate ⟨4,5,3⟩ ⟨4,3,1⟩ plan2151 0 0 = true := by decide +kernel
theorem block2182_0_0 : evaluate ⟨4,5,3⟩ ⟨4,2,1⟩ plan2182 0 0 = true := by decide +kernel
theorem block2183_0_0 : evaluate ⟨4,5,3⟩ ⟨4,4,1⟩ plan2183 0 0 = true := by decide +kernel
theorem block2235_0_0 : evaluate ⟨4,5,3⟩ ⟨4,1,1⟩ plan2235 0 0 = true := by decide +kernel
theorem block2346_0_0 : evaluate ⟨4,5,3⟩ ⟨3,5,1⟩ plan2346 0 0 = true := by decide +kernel
theorem block2356_0_0 : evaluate ⟨4,5,3⟩ ⟨3,1,3⟩ plan2356 0 0 = true := by decide +kernel
theorem block2357_0_0 : evaluate ⟨4,5,3⟩ ⟨4,1,2⟩ plan2357 0 0 = true := by decide +kernel
theorem block2498_0_0 : evaluate ⟨4,5,3⟩ ⟨4,1,3⟩ plan2498 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
