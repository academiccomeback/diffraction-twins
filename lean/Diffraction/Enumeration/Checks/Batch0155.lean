import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1692_0_0 : evaluate ⟨5,4,2⟩ ⟨4,3,2⟩ plan1692 0 0 = true := by decide +kernel
theorem block1737_0_0 : evaluate ⟨5,4,2⟩ ⟨3,2,1⟩ plan1737 0 0 = true := by decide +kernel
theorem block2092_0_0 : evaluate ⟨5,4,2⟩ ⟨4,1,1⟩ plan2092 0 0 = true := by decide +kernel
theorem block2130_0_0 : evaluate ⟨5,4,2⟩ ⟨3,3,2⟩ plan2130 0 0 = true := by decide +kernel
theorem block2134_0_0 : evaluate ⟨5,4,2⟩ ⟨4,2,2⟩ plan2134 0 0 = true := by decide +kernel
theorem block2156_0_0 : evaluate ⟨5,4,2⟩ ⟨3,3,1⟩ plan2156 0 0 = true := by decide +kernel
theorem block2157_0_0 : evaluate ⟨5,4,2⟩ ⟨4,2,1⟩ plan2157 0 0 = true := by decide +kernel
theorem block2240_0_0 : evaluate ⟨5,4,2⟩ ⟨3,2,2⟩ plan2240 0 0 = true := by decide +kernel
theorem block2243_0_0 : evaluate ⟨5,4,2⟩ ⟨4,3,1⟩ plan2243 0 0 = true := by decide +kernel
theorem block2359_0_0 : evaluate ⟨5,4,2⟩ ⟨4,4,1⟩ plan2359 0 0 = true := by decide +kernel
theorem block2372_0_0 : evaluate ⟨5,4,2⟩ ⟨3,1,2⟩ plan2372 0 0 = true := by decide +kernel
theorem block2373_0_0 : evaluate ⟨5,4,2⟩ ⟨5,3,1⟩ plan2373 0 0 = true := by decide +kernel
theorem block2473_0_0 : evaluate ⟨5,4,2⟩ ⟨3,4,1⟩ plan2473 0 0 = true := by decide +kernel
theorem block2484_0_0 : evaluate ⟨5,4,2⟩ ⟨4,1,2⟩ plan2484 0 0 = true := by decide +kernel
theorem block2485_0_0 : evaluate ⟨5,4,2⟩ ⟨5,2,1⟩ plan2485 0 0 = true := by decide +kernel
theorem block2583_0_0 : evaluate ⟨5,4,2⟩ ⟨5,1,1⟩ plan2583 0 0 = true := by decide +kernel
theorem block2584_0_0 : evaluate ⟨5,4,2⟩ ⟨5,1,2⟩ plan2584 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
