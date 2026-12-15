import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 11, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0999_0_0 : evaluate ⟨4,11,1⟩ ⟨4,8,1⟩ plan0999 0 0 = true := by decide +kernel
theorem block1258_0_0 : evaluate ⟨4,11,1⟩ ⟨4,7,1⟩ plan1258 0 0 = true := by decide +kernel
theorem block1350_0_0 : evaluate ⟨4,11,1⟩ ⟨3,2,1⟩ plan1350 0 0 = true := by decide +kernel
theorem block1351_0_0 : evaluate ⟨4,11,1⟩ ⟨3,3,1⟩ plan1351 0 0 = true := by decide +kernel
theorem block1352_0_0 : evaluate ⟨4,11,1⟩ ⟨3,4,1⟩ plan1352 0 0 = true := by decide +kernel
theorem block1353_0_0 : evaluate ⟨4,11,1⟩ ⟨3,5,1⟩ plan1353 0 0 = true := by decide +kernel
theorem block1354_0_0 : evaluate ⟨4,11,1⟩ ⟨3,6,1⟩ plan1354 0 0 = true := by decide +kernel
theorem block1355_0_0 : evaluate ⟨4,11,1⟩ ⟨3,7,1⟩ plan1355 0 0 = true := by decide +kernel
theorem block1356_0_0 : evaluate ⟨4,11,1⟩ ⟨3,8,1⟩ plan1356 0 0 = true := by decide +kernel
theorem block1357_0_0 : evaluate ⟨4,11,1⟩ ⟨3,9,1⟩ plan1357 0 0 = true := by decide +kernel
theorem block1358_0_0 : evaluate ⟨4,11,1⟩ ⟨3,10,1⟩ plan1358 0 0 = true := by decide +kernel
theorem block1519_0_0 : evaluate ⟨4,11,1⟩ ⟨4,6,1⟩ plan1519 0 0 = true := by decide +kernel
theorem block1748_0_0 : evaluate ⟨4,11,1⟩ ⟨4,5,1⟩ plan1748 0 0 = true := by decide +kernel
theorem block1981_0_0 : evaluate ⟨4,11,1⟩ ⟨4,4,1⟩ plan1981 0 0 = true := by decide +kernel
theorem block2153_0_0 : evaluate ⟨4,11,1⟩ ⟨4,3,1⟩ plan2153 0 0 = true := by decide +kernel
theorem block2311_0_0 : evaluate ⟨4,11,1⟩ ⟨4,2,1⟩ plan2311 0 0 = true := by decide +kernel
theorem block2510_0_0 : evaluate ⟨4,11,1⟩ ⟨4,1,1⟩ plan2510 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
