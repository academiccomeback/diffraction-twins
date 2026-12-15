import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 4, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2511_0_0 : evaluate ⟨5,4,1⟩ ⟨3,2,1⟩ plan2511 0 0 = true := by decide +kernel
theorem block2512_0_0 : evaluate ⟨5,4,1⟩ ⟨4,3,1⟩ plan2512 0 0 = true := by decide +kernel
theorem block2546_0_0 : evaluate ⟨5,4,1⟩ ⟨3,3,1⟩ plan2546 0 0 = true := by decide +kernel
theorem block2547_0_0 : evaluate ⟨5,4,1⟩ ⟨4,2,1⟩ plan2547 0 0 = true := by decide +kernel
theorem block2598_0_0 : evaluate ⟨5,4,1⟩ ⟨4,1,1⟩ plan2598 0 0 = true := by decide +kernel
theorem block2631_0_0 : evaluate ⟨5,4,1⟩ ⟨5,1,1⟩ plan2631 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
