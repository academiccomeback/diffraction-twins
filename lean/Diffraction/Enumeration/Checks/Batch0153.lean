import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1110_0_0 : evaluate ⟨9,2,2⟩ ⟨4,1,1⟩ plan1110 0 0 = true := by decide +kernel
theorem block1537_0_0 : evaluate ⟨9,2,2⟩ ⟨6,2,2⟩ plan1537 0 0 = true := by decide +kernel
theorem block1551_0_0 : evaluate ⟨9,2,2⟩ ⟨5,1,1⟩ plan1551 0 0 = true := by decide +kernel
theorem block1866_0_0 : evaluate ⟨9,2,2⟩ ⟨5,2,2⟩ plan1866 0 0 = true := by decide +kernel
theorem block1874_0_0 : evaluate ⟨9,2,2⟩ ⟨6,1,1⟩ plan1874 0 0 = true := by decide +kernel
theorem block2137_0_0 : evaluate ⟨9,2,2⟩ ⟨6,1,2⟩ plan2137 0 0 = true := by decide +kernel
theorem block2138_0_0 : evaluate ⟨9,2,2⟩ ⟨6,2,1⟩ plan2138 0 0 = true := by decide +kernel
theorem block2142_0_0 : evaluate ⟨9,2,2⟩ ⟨5,1,2⟩ plan2142 0 0 = true := by decide +kernel
theorem block2143_0_0 : evaluate ⟨9,2,2⟩ ⟨5,2,1⟩ plan2143 0 0 = true := by decide +kernel
theorem block2144_0_0 : evaluate ⟨9,2,2⟩ ⟨7,1,2⟩ plan2144 0 0 = true := by decide +kernel
theorem block2145_0_0 : evaluate ⟨9,2,2⟩ ⟨7,2,1⟩ plan2145 0 0 = true := by decide +kernel
theorem block2165_0_0 : evaluate ⟨9,2,2⟩ ⟨4,1,2⟩ plan2165 0 0 = true := by decide +kernel
theorem block2166_0_0 : evaluate ⟨9,2,2⟩ ⟨4,2,1⟩ plan2166 0 0 = true := by decide +kernel
theorem block2167_0_0 : evaluate ⟨9,2,2⟩ ⟨8,1,2⟩ plan2167 0 0 = true := by decide +kernel
theorem block2168_0_0 : evaluate ⟨9,2,2⟩ ⟨8,2,1⟩ plan2168 0 0 = true := by decide +kernel
theorem block2176_0_0 : evaluate ⟨9,2,2⟩ ⟨3,1,2⟩ plan2176 0 0 = true := by decide +kernel
theorem block2177_0_0 : evaluate ⟨9,2,2⟩ ⟨3,2,1⟩ plan2177 0 0 = true := by decide +kernel
theorem block2197_0_0 : evaluate ⟨9,2,2⟩ ⟨4,2,2⟩ plan2197 0 0 = true := by decide +kernel
theorem block2212_0_0 : evaluate ⟨9,2,2⟩ ⟨7,1,1⟩ plan2212 0 0 = true := by decide +kernel
theorem block2407_0_0 : evaluate ⟨9,2,2⟩ ⟨3,2,2⟩ plan2407 0 0 = true := by decide +kernel
theorem block2418_0_0 : evaluate ⟨9,2,2⟩ ⟨8,1,1⟩ plan2418 0 0 = true := by decide +kernel
theorem block2586_0_0 : evaluate ⟨9,2,2⟩ ⟨9,1,1⟩ plan2586 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
