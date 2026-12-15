import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (18, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1432_0_0 : evaluate ⟨18,2,2⟩ ⟨3,2,2⟩ plan1432 0 0 = true := by decide +kernel
theorem block1453_0_0 : evaluate ⟨18,2,2⟩ ⟨17,1,1⟩ plan1453 0 0 = true := by decide +kernel
theorem block1886_0_0 : evaluate ⟨18,2,2⟩ ⟨18,1,1⟩ plan1886 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
