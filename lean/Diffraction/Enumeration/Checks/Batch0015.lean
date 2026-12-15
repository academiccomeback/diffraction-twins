import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 8, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block2075_0_0 : evaluate ⟨4,8,1⟩ ⟨4,5,1⟩ plan2075 0 0 = true := by decide +kernel
theorem block2098_0_0 : evaluate ⟨4,8,1⟩ ⟨3,2,1⟩ plan2098 0 0 = true := by decide +kernel
theorem block2099_0_0 : evaluate ⟨4,8,1⟩ ⟨3,3,1⟩ plan2099 0 0 = true := by decide +kernel
theorem block2100_0_0 : evaluate ⟨4,8,1⟩ ⟨3,4,1⟩ plan2100 0 0 = true := by decide +kernel
theorem block2101_0_0 : evaluate ⟨4,8,1⟩ ⟨3,5,1⟩ plan2101 0 0 = true := by decide +kernel
theorem block2102_0_0 : evaluate ⟨4,8,1⟩ ⟨3,6,1⟩ plan2102 0 0 = true := by decide +kernel
theorem block2103_0_0 : evaluate ⟨4,8,1⟩ ⟨3,7,1⟩ plan2103 0 0 = true := by decide +kernel
theorem block2263_0_0 : evaluate ⟨4,8,1⟩ ⟨4,4,1⟩ plan2263 0 0 = true := by decide +kernel
theorem block2413_0_0 : evaluate ⟨4,8,1⟩ ⟨4,3,1⟩ plan2413 0 0 = true := by decide +kernel
theorem block2514_0_0 : evaluate ⟨4,8,1⟩ ⟨4,2,1⟩ plan2514 0 0 = true := by decide +kernel
theorem block2603_0_0 : evaluate ⟨4,8,1⟩ ⟨4,1,1⟩ plan2603 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
