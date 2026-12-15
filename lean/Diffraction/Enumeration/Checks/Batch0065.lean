import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 13, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0842_4_11 : evaluate ⟨4,13,1⟩ ⟨3,8,1⟩ plan0842 4 11 = true := by decide +kernel
theorem block0842_3_6 : evaluate ⟨4,13,1⟩ ⟨3,8,1⟩ plan0842 3 6 = true := by decide +kernel
theorem block0842_3_7 : evaluate ⟨4,13,1⟩ ⟨3,8,1⟩ plan0842 3 7 = true := by decide +kernel
theorem block0843_1_0 : evaluate ⟨4,13,1⟩ ⟨3,9,1⟩ plan0843 1 0 = true := by decide +kernel
theorem block0843_2_2 : evaluate ⟨4,13,1⟩ ⟨3,9,1⟩ plan0843 2 2 = true := by decide +kernel
theorem block0843_2_3 : evaluate ⟨4,13,1⟩ ⟨3,9,1⟩ plan0843 2 3 = true := by decide +kernel
theorem block0844_0_0 : evaluate ⟨4,13,1⟩ ⟨3,10,1⟩ plan0844 0 0 = true := by decide +kernel
theorem block0845_0_0 : evaluate ⟨4,13,1⟩ ⟨3,11,1⟩ plan0845 0 0 = true := by decide +kernel
theorem block0846_0_0 : evaluate ⟨4,13,1⟩ ⟨3,12,1⟩ plan0846 0 0 = true := by decide +kernel
theorem block0982_0_0 : evaluate ⟨4,13,1⟩ ⟨4,7,1⟩ plan0982 0 0 = true := by decide +kernel
theorem block1249_0_0 : evaluate ⟨4,13,1⟩ ⟨4,6,1⟩ plan1249 0 0 = true := by decide +kernel
theorem block1496_0_0 : evaluate ⟨4,13,1⟩ ⟨4,5,1⟩ plan1496 0 0 = true := by decide +kernel
theorem block1720_0_0 : evaluate ⟨4,13,1⟩ ⟨4,4,1⟩ plan1720 0 0 = true := by decide +kernel
theorem block1950_0_0 : evaluate ⟨4,13,1⟩ ⟨4,3,1⟩ plan1950 0 0 = true := by decide +kernel
theorem block2133_0_0 : evaluate ⟨4,13,1⟩ ⟨4,2,1⟩ plan2133 0 0 = true := by decide +kernel
theorem block2396_0_0 : evaluate ⟨4,13,1⟩ ⟨4,1,1⟩ plan2396 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
