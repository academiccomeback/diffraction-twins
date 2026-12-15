import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2628_0_0 : evaluate ⟨4,2,2⟩ ⟨3,1,2⟩ plan2628 0 0 = true := by decide +kernel
theorem block2629_0_0 : evaluate ⟨4,2,2⟩ ⟨3,2,1⟩ plan2629 0 0 = true := by decide +kernel
theorem block2633_0_0 : evaluate ⟨4,2,2⟩ ⟨4,1,1⟩ plan2633 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
