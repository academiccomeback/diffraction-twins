import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2087_0_0 : evaluate ⟨7,2,2⟩ ⟨4,1,1⟩ plan2087 0 0 = true := by decide +kernel
theorem block2366_0_0 : evaluate ⟨7,2,2⟩ ⟨4,2,2⟩ plan2366 0 0 = true := by decide +kernel
theorem block2378_0_0 : evaluate ⟨7,2,2⟩ ⟨5,1,1⟩ plan2378 0 0 = true := by decide +kernel
theorem block2458_0_0 : evaluate ⟨7,2,2⟩ ⟨5,1,2⟩ plan2458 0 0 = true := by decide +kernel
theorem block2459_0_0 : evaluate ⟨7,2,2⟩ ⟨5,2,1⟩ plan2459 0 0 = true := by decide +kernel
theorem block2467_0_0 : evaluate ⟨7,2,2⟩ ⟨4,1,2⟩ plan2467 0 0 = true := by decide +kernel
theorem block2468_0_0 : evaluate ⟨7,2,2⟩ ⟨4,2,1⟩ plan2468 0 0 = true := by decide +kernel
theorem block2469_0_0 : evaluate ⟨7,2,2⟩ ⟨6,1,2⟩ plan2469 0 0 = true := by decide +kernel
theorem block2470_0_0 : evaluate ⟨7,2,2⟩ ⟨6,2,1⟩ plan2470 0 0 = true := by decide +kernel
theorem block2474_0_0 : evaluate ⟨7,2,2⟩ ⟨3,1,2⟩ plan2474 0 0 = true := by decide +kernel
theorem block2475_0_0 : evaluate ⟨7,2,2⟩ ⟨3,2,1⟩ plan2475 0 0 = true := by decide +kernel
theorem block2517_0_0 : evaluate ⟨7,2,2⟩ ⟨3,2,2⟩ plan2517 0 0 = true := by decide +kernel
theorem block2525_0_0 : evaluate ⟨7,2,2⟩ ⟨6,1,1⟩ plan2525 0 0 = true := by decide +kernel
theorem block2620_0_0 : evaluate ⟨7,2,2⟩ ⟨7,1,1⟩ plan2620 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
