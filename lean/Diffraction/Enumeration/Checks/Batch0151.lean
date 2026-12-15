import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2285_0_0 : evaluate ⟨4,3,3⟩ ⟨3,2,2⟩ plan2285 0 0 = true := by decide +kernel
theorem block2330_0_0 : evaluate ⟨4,3,3⟩ ⟨3,2,3⟩ plan2330 0 0 = true := by decide +kernel
theorem block2331_0_0 : evaluate ⟨4,3,3⟩ ⟨3,3,2⟩ plan2331 0 0 = true := by decide +kernel
theorem block2352_0_0 : evaluate ⟨4,3,3⟩ ⟨3,1,2⟩ plan2352 0 0 = true := by decide +kernel
theorem block2353_0_0 : evaluate ⟨4,3,3⟩ ⟨3,2,1⟩ plan2353 0 0 = true := by decide +kernel
theorem block2354_0_0 : evaluate ⟨4,3,3⟩ ⟨4,2,2⟩ plan2354 0 0 = true := by decide +kernel
theorem block2559_0_0 : evaluate ⟨4,3,3⟩ ⟨3,1,3⟩ plan2559 0 0 = true := by decide +kernel
theorem block2560_0_0 : evaluate ⟨4,3,3⟩ ⟨3,3,1⟩ plan2560 0 0 = true := by decide +kernel
theorem block2561_0_0 : evaluate ⟨4,3,3⟩ ⟨4,1,2⟩ plan2561 0 0 = true := by decide +kernel
theorem block2562_0_0 : evaluate ⟨4,3,3⟩ ⟨4,2,1⟩ plan2562 0 0 = true := by decide +kernel
theorem block2588_0_0 : evaluate ⟨4,3,3⟩ ⟨4,1,1⟩ plan2588 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
