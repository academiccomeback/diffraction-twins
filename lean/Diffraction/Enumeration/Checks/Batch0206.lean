import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1529_0_0 : evaluate ⟨8,4,2⟩ ⟨5,1,2⟩ plan1529 0 0 = true := by decide +kernel
theorem block1726_0_0 : evaluate ⟨8,4,2⟩ ⟨4,4,1⟩ plan1726 0 0 = true := by decide +kernel
theorem block1739_0_0 : evaluate ⟨8,4,2⟩ ⟨6,1,2⟩ plan1739 0 0 = true := by decide +kernel
theorem block1781_0_0 : evaluate ⟨8,4,2⟩ ⟨3,4,2⟩ plan1781 0 0 = true := by decide +kernel
theorem block1786_0_0 : evaluate ⟨8,4,2⟩ ⟨7,1,1⟩ plan1786 0 0 = true := by decide +kernel
theorem block1958_0_0 : evaluate ⟨8,4,2⟩ ⟨3,4,1⟩ plan1958 0 0 = true := by decide +kernel
theorem block1959_0_0 : evaluate ⟨8,4,2⟩ ⟨7,1,2⟩ plan1959 0 0 = true := by decide +kernel
theorem block2026_0_0 : evaluate ⟨8,4,2⟩ ⟨8,2,1⟩ plan2026 0 0 = true := by decide +kernel
theorem block2233_0_0 : evaluate ⟨8,4,2⟩ ⟨8,1,2⟩ plan2233 0 0 = true := by decide +kernel
theorem block2423_0_0 : evaluate ⟨8,4,2⟩ ⟨8,1,1⟩ plan2423 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
