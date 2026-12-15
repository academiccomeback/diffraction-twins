import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 3, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2427_0_0 : evaluate ⟨7,3,1⟩ ⟨4,1,1⟩ plan2427 0 0 = true := by decide +kernel
theorem block2452_0_0 : evaluate ⟨7,3,1⟩ ⟨3,2,1⟩ plan2452 0 0 = true := by decide +kernel
theorem block2453_0_0 : evaluate ⟨7,3,1⟩ ⟨4,2,1⟩ plan2453 0 0 = true := by decide +kernel
theorem block2454_0_0 : evaluate ⟨7,3,1⟩ ⟨5,2,1⟩ plan2454 0 0 = true := by decide +kernel
theorem block2455_0_0 : evaluate ⟨7,3,1⟩ ⟨6,2,1⟩ plan2455 0 0 = true := by decide +kernel
theorem block2518_0_0 : evaluate ⟨7,3,1⟩ ⟨4,3,1⟩ plan2518 0 0 = true := by decide +kernel
theorem block2526_0_0 : evaluate ⟨7,3,1⟩ ⟨5,1,1⟩ plan2526 0 0 = true := by decide +kernel
theorem block2590_0_0 : evaluate ⟨7,3,1⟩ ⟨3,3,1⟩ plan2590 0 0 = true := by decide +kernel
theorem block2592_0_0 : evaluate ⟨7,3,1⟩ ⟨6,1,1⟩ plan2592 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
