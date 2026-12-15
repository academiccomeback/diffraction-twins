import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 7, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2286_0_0 : evaluate ⟨4,7,1⟩ ⟨3,2,1⟩ plan2286 0 0 = true := by decide +kernel
theorem block2287_0_0 : evaluate ⟨4,7,1⟩ ⟨3,3,1⟩ plan2287 0 0 = true := by decide +kernel
theorem block2288_0_0 : evaluate ⟨4,7,1⟩ ⟨3,4,1⟩ plan2288 0 0 = true := by decide +kernel
theorem block2289_0_0 : evaluate ⟨4,7,1⟩ ⟨3,5,1⟩ plan2289 0 0 = true := by decide +kernel
theorem block2290_0_0 : evaluate ⟨4,7,1⟩ ⟨3,6,1⟩ plan2290 0 0 = true := by decide +kernel
theorem block2358_0_0 : evaluate ⟨4,7,1⟩ ⟨4,4,1⟩ plan2358 0 0 = true := by decide +kernel
theorem block2481_0_0 : evaluate ⟨4,7,1⟩ ⟨4,3,1⟩ plan2481 0 0 = true := by decide +kernel
theorem block2564_0_0 : evaluate ⟨4,7,1⟩ ⟨4,2,1⟩ plan2564 0 0 = true := by decide +kernel
theorem block2622_0_0 : evaluate ⟨4,7,1⟩ ⟨4,1,1⟩ plan2622 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
