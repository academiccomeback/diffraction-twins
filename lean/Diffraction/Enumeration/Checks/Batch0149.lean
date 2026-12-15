import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2308_0_0 : evaluate ⟨4,4,2⟩ ⟨3,3,2⟩ plan2308 0 0 = true := by decide +kernel
theorem block2332_0_0 : evaluate ⟨4,4,2⟩ ⟨3,2,1⟩ plan2332 0 0 = true := by decide +kernel
theorem block2456_0_0 : evaluate ⟨4,4,2⟩ ⟨3,2,2⟩ plan2456 0 0 = true := by decide +kernel
theorem block2461_0_0 : evaluate ⟨4,4,2⟩ ⟨3,3,1⟩ plan2461 0 0 = true := by decide +kernel
theorem block2520_0_0 : evaluate ⟨4,4,2⟩ ⟨4,3,1⟩ plan2520 0 0 = true := by decide +kernel
theorem block2563_0_0 : evaluate ⟨4,4,2⟩ ⟨4,2,1⟩ plan2563 0 0 = true := by decide +kernel
theorem block2569_0_0 : evaluate ⟨4,4,2⟩ ⟨3,4,1⟩ plan2569 0 0 = true := by decide +kernel
theorem block2575_0_0 : evaluate ⟨4,4,2⟩ ⟨3,1,2⟩ plan2575 0 0 = true := by decide +kernel
theorem block2602_0_0 : evaluate ⟨4,4,2⟩ ⟨4,1,1⟩ plan2602 0 0 = true := by decide +kernel
theorem block2617_0_0 : evaluate ⟨4,4,2⟩ ⟨4,1,2⟩ plan2617 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
