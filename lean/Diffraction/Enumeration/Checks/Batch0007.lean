import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 3, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2222_0_0 : evaluate ⟨8,3,1⟩ ⟨4,1,1⟩ plan2222 0 0 = true := by decide +kernel
theorem block2301_0_0 : evaluate ⟨8,3,1⟩ ⟨3,2,1⟩ plan2301 0 0 = true := by decide +kernel
theorem block2302_0_0 : evaluate ⟨8,3,1⟩ ⟨4,2,1⟩ plan2302 0 0 = true := by decide +kernel
theorem block2303_0_0 : evaluate ⟨8,3,1⟩ ⟨5,2,1⟩ plan2303 0 0 = true := by decide +kernel
theorem block2304_0_0 : evaluate ⟨8,3,1⟩ ⟨6,2,1⟩ plan2304 0 0 = true := by decide +kernel
theorem block2305_0_0 : evaluate ⟨8,3,1⟩ ⟨7,2,1⟩ plan2305 0 0 = true := by decide +kernel
theorem block2349_0_0 : evaluate ⟨8,3,1⟩ ⟨5,3,1⟩ plan2349 0 0 = true := by decide +kernel
theorem block2368_0_0 : evaluate ⟨8,3,1⟩ ⟨5,1,1⟩ plan2368 0 0 = true := by decide +kernel
theorem block2477_0_0 : evaluate ⟨8,3,1⟩ ⟨4,3,1⟩ plan2477 0 0 = true := by decide +kernel
theorem block2488_0_0 : evaluate ⟨8,3,1⟩ ⟨6,1,1⟩ plan2488 0 0 = true := by decide +kernel
theorem block2557_0_0 : evaluate ⟨8,3,1⟩ ⟨3,3,1⟩ plan2557 0 0 = true := by decide +kernel
theorem block2568_0_0 : evaluate ⟨8,3,1⟩ ⟨7,1,1⟩ plan2568 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
