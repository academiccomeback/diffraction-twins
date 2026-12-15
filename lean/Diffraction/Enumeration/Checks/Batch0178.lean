import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 6, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2158_0_0 : evaluate ⟨5,6,2⟩ ⟨5,2,1⟩ plan2158 0 0 = true := by decide +kernel
theorem block2207_0_0 : evaluate ⟨5,6,2⟩ ⟨3,6,1⟩ plan2207 0 0 = true := by decide +kernel
theorem block2217_0_0 : evaluate ⟨5,6,2⟩ ⟨4,1,2⟩ plan2217 0 0 = true := by decide +kernel
theorem block2392_0_0 : evaluate ⟨5,6,2⟩ ⟨5,1,1⟩ plan2392 0 0 = true := by decide +kernel
theorem block2492_0_0 : evaluate ⟨5,6,2⟩ ⟨5,1,2⟩ plan2492 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
