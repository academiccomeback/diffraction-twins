import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2295_0_0 : evaluate ⟨6,4,1⟩ ⟨3,2,1⟩ plan2295 0 0 = true := by decide +kernel
theorem block2296_0_0 : evaluate ⟨6,4,1⟩ ⟨5,3,1⟩ plan2296 0 0 = true := by decide +kernel
theorem block2399_0_0 : evaluate ⟨6,4,1⟩ ⟨4,2,1⟩ plan2399 0 0 = true := by decide +kernel
theorem block2400_0_0 : evaluate ⟨6,4,1⟩ ⟨4,3,1⟩ plan2400 0 0 = true := by decide +kernel
theorem block2432_0_0 : evaluate ⟨6,4,1⟩ ⟨4,1,1⟩ plan2432 0 0 = true := by decide +kernel
theorem block2450_0_0 : evaluate ⟨6,4,1⟩ ⟨3,3,1⟩ plan2450 0 0 = true := by decide +kernel
theorem block2451_0_0 : evaluate ⟨6,4,1⟩ ⟨5,2,1⟩ plan2451 0 0 = true := by decide +kernel
theorem block2572_0_0 : evaluate ⟨6,4,1⟩ ⟨3,4,1⟩ plan2572 0 0 = true := by decide +kernel
theorem block2580_0_0 : evaluate ⟨6,4,1⟩ ⟨5,1,1⟩ plan2580 0 0 = true := by decide +kernel
theorem block2625_0_0 : evaluate ⟨6,4,1⟩ ⟨6,1,1⟩ plan2625 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
