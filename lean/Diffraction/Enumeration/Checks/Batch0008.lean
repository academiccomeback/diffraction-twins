import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 5, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2291_0_0 : evaluate ⟨5,5,1⟩ ⟨3,2,1⟩ plan2291 0 0 = true := by decide +kernel
theorem block2292_0_0 : evaluate ⟨5,5,1⟩ ⟨4,4,1⟩ plan2292 0 0 = true := by decide +kernel
theorem block2397_0_0 : evaluate ⟨5,5,1⟩ ⟨3,3,1⟩ plan2397 0 0 = true := by decide +kernel
theorem block2398_0_0 : evaluate ⟨5,5,1⟩ ⟨4,3,1⟩ plan2398 0 0 = true := by decide +kernel
theorem block2448_0_0 : evaluate ⟨5,5,1⟩ ⟨3,4,1⟩ plan2448 0 0 = true := by decide +kernel
theorem block2449_0_0 : evaluate ⟨5,5,1⟩ ⟨4,2,1⟩ plan2449 0 0 = true := by decide +kernel
theorem block2537_0_0 : evaluate ⟨5,5,1⟩ ⟨4,1,1⟩ plan2537 0 0 = true := by decide +kernel
theorem block2577_0_0 : evaluate ⟨5,5,1⟩ ⟨5,2,1⟩ plan2577 0 0 = true := by decide +kernel
theorem block2623_0_0 : evaluate ⟨5,5,1⟩ ⟨5,1,1⟩ plan2623 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
