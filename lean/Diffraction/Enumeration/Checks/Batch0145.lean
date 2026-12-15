import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2551_0_0 : evaluate ⟨4,3,2⟩ ⟨3,2,2⟩ plan2551 0 0 = true := by decide +kernel
theorem block2558_0_0 : evaluate ⟨4,3,2⟩ ⟨3,2,1⟩ plan2558 0 0 = true := by decide +kernel
theorem block2608_0_0 : evaluate ⟨4,3,2⟩ ⟨3,3,1⟩ plan2608 0 0 = true := by decide +kernel
theorem block2612_0_0 : evaluate ⟨4,3,2⟩ ⟨3,1,2⟩ plan2612 0 0 = true := by decide +kernel
theorem block2613_0_0 : evaluate ⟨4,3,2⟩ ⟨4,2,1⟩ plan2613 0 0 = true := by decide +kernel
theorem block2626_0_0 : evaluate ⟨4,3,2⟩ ⟨4,1,1⟩ plan2626 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
