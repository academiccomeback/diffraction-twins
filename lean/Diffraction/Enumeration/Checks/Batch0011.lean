import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 4, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2043_0_0 : evaluate ⟨7,4,1⟩ ⟨3,2,1⟩ plan2043 0 0 = true := by decide +kernel
theorem block2044_0_0 : evaluate ⟨7,4,1⟩ ⟨6,3,1⟩ plan2044 0 0 = true := by decide +kernel
theorem block2088_0_0 : evaluate ⟨7,4,1⟩ ⟨4,1,1⟩ plan2088 0 0 = true := by decide +kernel
theorem block2115_0_0 : evaluate ⟨7,4,1⟩ ⟨4,2,1⟩ plan2115 0 0 = true := by decide +kernel
theorem block2116_0_0 : evaluate ⟨7,4,1⟩ ⟨5,3,1⟩ plan2116 0 0 = true := by decide +kernel
theorem block2238_0_0 : evaluate ⟨7,4,1⟩ ⟨4,3,1⟩ plan2238 0 0 = true := by decide +kernel
theorem block2239_0_0 : evaluate ⟨7,4,1⟩ ⟨5,2,1⟩ plan2239 0 0 = true := by decide +kernel
theorem block2299_0_0 : evaluate ⟨7,4,1⟩ ⟨3,3,1⟩ plan2299 0 0 = true := by decide +kernel
theorem block2300_0_0 : evaluate ⟨7,4,1⟩ ⟨6,2,1⟩ plan2300 0 0 = true := by decide +kernel
theorem block2367_0_0 : evaluate ⟨7,4,1⟩ ⟨4,4,1⟩ plan2367 0 0 = true := by decide +kernel
theorem block2379_0_0 : evaluate ⟨7,4,1⟩ ⟨5,1,1⟩ plan2379 0 0 = true := by decide +kernel
theorem block2519_0_0 : evaluate ⟨7,4,1⟩ ⟨3,4,1⟩ plan2519 0 0 = true := by decide +kernel
theorem block2527_0_0 : evaluate ⟨7,4,1⟩ ⟨6,1,1⟩ plan2527 0 0 = true := by decide +kernel
theorem block2621_0_0 : evaluate ⟨7,4,1⟩ ⟨7,1,1⟩ plan2621 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
