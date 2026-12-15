import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1112_0_0 : evaluate ⟨7,3,2⟩ ⟨4,1,1⟩ plan1112 0 0 = true := by decide +kernel
theorem block1466_0_0 : evaluate ⟨7,3,2⟩ ⟨6,2,2⟩ plan1466 0 0 = true := by decide +kernel
theorem block1501_0_0 : evaluate ⟨7,3,2⟩ ⟨3,2,1⟩ plan1501 0 0 = true := by decide +kernel
theorem block1695_0_0 : evaluate ⟨7,3,2⟩ ⟨5,2,2⟩ plan1695 0 0 = true := by decide +kernel
theorem block1723_0_0 : evaluate ⟨7,3,2⟩ ⟨4,2,1⟩ plan1723 0 0 = true := by decide +kernel
theorem block1784_0_0 : evaluate ⟨7,3,2⟩ ⟨4,3,2⟩ plan1784 0 0 = true := by decide +kernel
theorem block1793_0_0 : evaluate ⟨7,3,2⟩ ⟨5,1,1⟩ plan1793 0 0 = true := by decide +kernel
theorem block1939_0_0 : evaluate ⟨7,3,2⟩ ⟨4,2,2⟩ plan1939 0 0 = true := by decide +kernel
theorem block1957_0_0 : evaluate ⟨7,3,2⟩ ⟨5,2,1⟩ plan1957 0 0 = true := by decide +kernel
theorem block2068_0_0 : evaluate ⟨7,3,2⟩ ⟨6,3,1⟩ plan2068 0 0 = true := by decide +kernel
theorem block2077_0_0 : evaluate ⟨7,3,2⟩ ⟨3,1,2⟩ plan2077 0 0 = true := by decide +kernel
theorem block2128_0_0 : evaluate ⟨7,3,2⟩ ⟨3,2,2⟩ plan2128 0 0 = true := by decide +kernel
theorem block2136_0_0 : evaluate ⟨7,3,2⟩ ⟨6,2,1⟩ plan2136 0 0 = true := by decide +kernel
theorem block2175_0_0 : evaluate ⟨7,3,2⟩ ⟨5,3,1⟩ plan2175 0 0 = true := by decide +kernel
theorem block2196_0_0 : evaluate ⟨7,3,2⟩ ⟨4,1,2⟩ plan2196 0 0 = true := by decide +kernel
theorem block2245_0_0 : evaluate ⟨7,3,2⟩ ⟨4,3,1⟩ plan2245 0 0 = true := by decide +kernel
theorem block2257_0_0 : evaluate ⟨7,3,2⟩ ⟨5,1,2⟩ plan2257 0 0 = true := by decide +kernel
theorem block2270_0_0 : evaluate ⟨7,3,2⟩ ⟨3,3,2⟩ plan2270 0 0 = true := by decide +kernel
theorem block2275_0_0 : evaluate ⟨7,3,2⟩ ⟨6,1,1⟩ plan2275 0 0 = true := by decide +kernel
theorem block2314_0_0 : evaluate ⟨7,3,2⟩ ⟨6,1,2⟩ plan2314 0 0 = true := by decide +kernel
theorem block2322_0_0 : evaluate ⟨7,3,2⟩ ⟨3,3,1⟩ plan2322 0 0 = true := by decide +kernel
theorem block2386_0_0 : evaluate ⟨7,3,2⟩ ⟨7,2,1⟩ plan2386 0 0 = true := by decide +kernel
theorem block2573_0_0 : evaluate ⟨7,3,2⟩ ⟨7,1,1⟩ plan2573 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
