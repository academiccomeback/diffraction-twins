import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2431_0_0 : evaluate ⟨6,2,2⟩ ⟨4,1,1⟩ plan2431 0 0 = true := by decide +kernel
theorem block2553_0_0 : evaluate ⟨6,2,2⟩ ⟨4,1,2⟩ plan2553 0 0 = true := by decide +kernel
theorem block2554_0_0 : evaluate ⟨6,2,2⟩ ⟨4,2,1⟩ plan2554 0 0 = true := by decide +kernel
theorem block2555_0_0 : evaluate ⟨6,2,2⟩ ⟨5,1,2⟩ plan2555 0 0 = true := by decide +kernel
theorem block2556_0_0 : evaluate ⟨6,2,2⟩ ⟨5,2,1⟩ plan2556 0 0 = true := by decide +kernel
theorem block2566_0_0 : evaluate ⟨6,2,2⟩ ⟨3,1,2⟩ plan2566 0 0 = true := by decide +kernel
theorem block2567_0_0 : evaluate ⟨6,2,2⟩ ⟨3,2,1⟩ plan2567 0 0 = true := by decide +kernel
theorem block2571_0_0 : evaluate ⟨6,2,2⟩ ⟨3,2,2⟩ plan2571 0 0 = true := by decide +kernel
theorem block2578_0_0 : evaluate ⟨6,2,2⟩ ⟨5,1,1⟩ plan2578 0 0 = true := by decide +kernel
theorem block2624_0_0 : evaluate ⟨6,2,2⟩ ⟨6,1,1⟩ plan2624 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
