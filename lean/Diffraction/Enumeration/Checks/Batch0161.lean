import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 6, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1431_0_0 : evaluate ⟨4,6,2⟩ ⟨3,5,2⟩ plan1431 0 0 = true := by decide +kernel
theorem block1495_0_0 : evaluate ⟨4,6,2⟩ ⟨3,2,1⟩ plan1495 0 0 = true := by decide +kernel
theorem block1679_0_0 : evaluate ⟨4,6,2⟩ ⟨3,4,2⟩ plan1679 0 0 = true := by decide +kernel
theorem block1715_0_0 : evaluate ⟨4,6,2⟩ ⟨3,3,1⟩ plan1715 0 0 = true := by decide +kernel
theorem block1788_0_0 : evaluate ⟨4,6,2⟩ ⟨4,3,2⟩ plan1788 0 0 = true := by decide +kernel
theorem block1931_0_0 : evaluate ⟨4,6,2⟩ ⟨3,3,2⟩ plan1931 0 0 = true := by decide +kernel
theorem block1949_0_0 : evaluate ⟨4,6,2⟩ ⟨3,4,1⟩ plan1949 0 0 = true := by decide +kernel
theorem block2074_0_0 : evaluate ⟨4,6,2⟩ ⟨4,5,1⟩ plan2074 0 0 = true := by decide +kernel
theorem block2127_0_0 : evaluate ⟨4,6,2⟩ ⟨3,2,2⟩ plan2127 0 0 = true := by decide +kernel
theorem block2132_0_0 : evaluate ⟨4,6,2⟩ ⟨3,5,1⟩ plan2132 0 0 = true := by decide +kernel
theorem block2184_0_0 : evaluate ⟨4,6,2⟩ ⟨4,4,1⟩ plan2184 0 0 = true := by decide +kernel
theorem block2251_0_0 : evaluate ⟨4,6,2⟩ ⟨4,3,1⟩ plan2251 0 0 = true := by decide +kernel
theorem block2274_0_0 : evaluate ⟨4,6,2⟩ ⟨4,2,2⟩ plan2274 0 0 = true := by decide +kernel
theorem block2320_0_0 : evaluate ⟨4,6,2⟩ ⟨4,2,1⟩ plan2320 0 0 = true := by decide +kernel
theorem block2371_0_0 : evaluate ⟨4,6,2⟩ ⟨3,6,1⟩ plan2371 0 0 = true := by decide +kernel
theorem block2383_0_0 : evaluate ⟨4,6,2⟩ ⟨3,1,2⟩ plan2383 0 0 = true := by decide +kernel
theorem block2442_0_0 : evaluate ⟨4,6,2⟩ ⟨4,1,1⟩ plan2442 0 0 = true := by decide +kernel
theorem block2570_0_0 : evaluate ⟨4,6,2⟩ ⟨4,1,2⟩ plan2570 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
