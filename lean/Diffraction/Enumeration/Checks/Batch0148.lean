import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2312_0_0 : evaluate ⟨5,3,2⟩ ⟨4,2,2⟩ plan2312 0 0 = true := by decide +kernel
theorem block2336_0_0 : evaluate ⟨5,3,2⟩ ⟨3,2,1⟩ plan2336 0 0 = true := by decide +kernel
theorem block2436_0_0 : evaluate ⟨5,3,2⟩ ⟨4,1,1⟩ plan2436 0 0 = true := by decide +kernel
theorem block2457_0_0 : evaluate ⟨5,3,2⟩ ⟨3,2,2⟩ plan2457 0 0 = true := by decide +kernel
theorem block2464_0_0 : evaluate ⟨5,3,2⟩ ⟨4,2,1⟩ plan2464 0 0 = true := by decide +kernel
theorem block2516_0_0 : evaluate ⟨5,3,2⟩ ⟨4,3,1⟩ plan2516 0 0 = true := by decide +kernel
theorem block2523_0_0 : evaluate ⟨5,3,2⟩ ⟨3,1,2⟩ plan2523 0 0 = true := by decide +kernel
theorem block2552_0_0 : evaluate ⟨5,3,2⟩ ⟨3,3,1⟩ plan2552 0 0 = true := by decide +kernel
theorem block2565_0_0 : evaluate ⟨5,3,2⟩ ⟨4,1,2⟩ plan2565 0 0 = true := by decide +kernel
theorem block2576_0_0 : evaluate ⟨5,3,2⟩ ⟨5,2,1⟩ plan2576 0 0 = true := by decide +kernel
theorem block2618_0_0 : evaluate ⟨5,3,2⟩ ⟨5,1,1⟩ plan2618 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
