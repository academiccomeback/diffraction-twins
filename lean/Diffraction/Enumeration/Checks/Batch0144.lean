import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2597_0_0 : evaluate ⟨5,2,2⟩ ⟨4,1,1⟩ plan2597 0 0 = true := by decide +kernel
theorem block2606_0_0 : evaluate ⟨5,2,2⟩ ⟨4,1,2⟩ plan2606 0 0 = true := by decide +kernel
theorem block2607_0_0 : evaluate ⟨5,2,2⟩ ⟨4,2,1⟩ plan2607 0 0 = true := by decide +kernel
theorem block2609_0_0 : evaluate ⟨5,2,2⟩ ⟨3,1,2⟩ plan2609 0 0 = true := by decide +kernel
theorem block2610_0_0 : evaluate ⟨5,2,2⟩ ⟨3,2,1⟩ plan2610 0 0 = true := by decide +kernel
theorem block2630_0_0 : evaluate ⟨5,2,2⟩ ⟨5,1,1⟩ plan2630 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
