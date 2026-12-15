import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2039_0_0 : evaluate ⟨5,6,1⟩ ⟨3,2,1⟩ plan2039 0 0 = true := by decide +kernel
theorem block2040_0_0 : evaluate ⟨5,6,1⟩ ⟨4,5,1⟩ plan2040 0 0 = true := by decide +kernel
theorem block2104_0_0 : evaluate ⟨5,6,1⟩ ⟨3,3,1⟩ plan2104 0 0 = true := by decide +kernel
theorem block2105_0_0 : evaluate ⟨5,6,1⟩ ⟨4,4,1⟩ plan2105 0 0 = true := by decide +kernel
theorem block2236_0_0 : evaluate ⟨5,6,1⟩ ⟨3,4,1⟩ plan2236 0 0 = true := by decide +kernel
theorem block2237_0_0 : evaluate ⟨5,6,1⟩ ⟨4,3,1⟩ plan2237 0 0 = true := by decide +kernel
theorem block2293_0_0 : evaluate ⟨5,6,1⟩ ⟨3,5,1⟩ plan2293 0 0 = true := by decide +kernel
theorem block2294_0_0 : evaluate ⟨5,6,1⟩ ⟨4,2,1⟩ plan2294 0 0 = true := by decide +kernel
theorem block2374_0_0 : evaluate ⟨5,6,1⟩ ⟨5,3,1⟩ plan2374 0 0 = true := by decide +kernel
theorem block2437_0_0 : evaluate ⟨5,6,1⟩ ⟨4,1,1⟩ plan2437 0 0 = true := by decide +kernel
theorem block2524_0_0 : evaluate ⟨5,6,1⟩ ⟨5,2,1⟩ plan2524 0 0 = true := by decide +kernel
theorem block2619_0_0 : evaluate ⟨5,6,1⟩ ⟨5,1,1⟩ plan2619 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
