import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 5, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2543_0_0 : evaluate ⟨4,5,1⟩ ⟨3,2,1⟩ plan2543 0 0 = true := by decide +kernel
theorem block2544_0_0 : evaluate ⟨4,5,1⟩ ⟨3,3,1⟩ plan2544 0 0 = true := by decide +kernel
theorem block2545_0_0 : evaluate ⟨4,5,1⟩ ⟨3,4,1⟩ plan2545 0 0 = true := by decide +kernel
theorem block2614_0_0 : evaluate ⟨4,5,1⟩ ⟨4,2,1⟩ plan2614 0 0 = true := by decide +kernel
theorem block2632_0_0 : evaluate ⟨4,5,1⟩ ⟨4,1,1⟩ plan2632 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
