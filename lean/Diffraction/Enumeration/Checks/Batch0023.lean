import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (12, 3, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0762_0_0 : evaluate ⟨12,3,1⟩ ⟨4,1,1⟩ plan0762 0 0 = true := by decide +kernel
theorem block0993_0_0 : evaluate ⟨12,3,1⟩ ⟨9,3,1⟩ plan0993 0 0 = true := by decide +kernel
theorem block1004_0_0 : evaluate ⟨12,3,1⟩ ⟨5,1,1⟩ plan1004 0 0 = true := by decide +kernel
theorem block1257_0_0 : evaluate ⟨12,3,1⟩ ⟨8,3,1⟩ plan1257 0 0 = true := by decide +kernel
theorem block1263_0_0 : evaluate ⟨12,3,1⟩ ⟨6,1,1⟩ plan1263 0 0 = true := by decide +kernel
theorem block1406_0_0 : evaluate ⟨12,3,1⟩ ⟨3,2,1⟩ plan1406 0 0 = true := by decide +kernel
theorem block1407_0_0 : evaluate ⟨12,3,1⟩ ⟨4,2,1⟩ plan1407 0 0 = true := by decide +kernel
theorem block1408_0_0 : evaluate ⟨12,3,1⟩ ⟨5,2,1⟩ plan1408 0 0 = true := by decide +kernel
theorem block1409_0_0 : evaluate ⟨12,3,1⟩ ⟨6,2,1⟩ plan1409 0 0 = true := by decide +kernel
theorem block1410_0_0 : evaluate ⟨12,3,1⟩ ⟨7,2,1⟩ plan1410 0 0 = true := by decide +kernel
theorem block1411_0_0 : evaluate ⟨12,3,1⟩ ⟨8,2,1⟩ plan1411 0 0 = true := by decide +kernel
theorem block1412_0_0 : evaluate ⟨12,3,1⟩ ⟨9,2,1⟩ plan1412 0 0 = true := by decide +kernel
theorem block1413_0_0 : evaluate ⟨12,3,1⟩ ⟨10,2,1⟩ plan1413 0 0 = true := by decide +kernel
theorem block1414_0_0 : evaluate ⟨12,3,1⟩ ⟨11,2,1⟩ plan1414 0 0 = true := by decide +kernel
theorem block1512_0_0 : evaluate ⟨12,3,1⟩ ⟨7,3,1⟩ plan1512 0 0 = true := by decide +kernel
theorem block1532_0_0 : evaluate ⟨12,3,1⟩ ⟨7,1,1⟩ plan1532 0 0 = true := by decide +kernel
theorem block1742_0_0 : evaluate ⟨12,3,1⟩ ⟨6,3,1⟩ plan1742 0 0 = true := by decide +kernel
theorem block1752_0_0 : evaluate ⟨12,3,1⟩ ⟨8,1,1⟩ plan1752 0 0 = true := by decide +kernel
theorem block1976_0_0 : evaluate ⟨12,3,1⟩ ⟨5,3,1⟩ plan1976 0 0 = true := by decide +kernel
theorem block1994_0_0 : evaluate ⟨12,3,1⟩ ⟨9,1,1⟩ plan1994 0 0 = true := by decide +kernel
theorem block2147_0_0 : evaluate ⟨12,3,1⟩ ⟨4,3,1⟩ plan2147 0 0 = true := by decide +kernel
theorem block2170_0_0 : evaluate ⟨12,3,1⟩ ⟨10,1,1⟩ plan2170 0 0 = true := by decide +kernel
theorem block2309_0_0 : evaluate ⟨12,3,1⟩ ⟨3,3,1⟩ plan2309 0 0 = true := by decide +kernel
theorem block2319_0_0 : evaluate ⟨12,3,1⟩ ⟨11,1,1⟩ plan2319 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
