import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1766_0_0 : evaluate ⟨4,9,1⟩ ⟨4,6,1⟩ plan1766 0 0 = true := by decide +kernel
theorem block1891_0_0 : evaluate ⟨4,9,1⟩ ⟨3,2,1⟩ plan1891 0 0 = true := by decide +kernel
theorem block1892_0_0 : evaluate ⟨4,9,1⟩ ⟨3,3,1⟩ plan1892 0 0 = true := by decide +kernel
theorem block1893_0_0 : evaluate ⟨4,9,1⟩ ⟨3,4,1⟩ plan1893 0 0 = true := by decide +kernel
theorem block1894_0_0 : evaluate ⟨4,9,1⟩ ⟨3,5,1⟩ plan1894 0 0 = true := by decide +kernel
theorem block1895_0_0 : evaluate ⟨4,9,1⟩ ⟨3,6,1⟩ plan1895 0 0 = true := by decide +kernel
theorem block1896_0_0 : evaluate ⟨4,9,1⟩ ⟨3,7,1⟩ plan1896 0 0 = true := by decide +kernel
theorem block1897_0_0 : evaluate ⟨4,9,1⟩ ⟨3,8,1⟩ plan1897 0 0 = true := by decide +kernel
theorem block2004_0_0 : evaluate ⟨4,9,1⟩ ⟨4,5,1⟩ plan2004 0 0 = true := by decide +kernel
theorem block2185_0_0 : evaluate ⟨4,9,1⟩ ⟨4,4,1⟩ plan2185 0 0 = true := by decide +kernel
theorem block2335_0_0 : evaluate ⟨4,9,1⟩ ⟨4,3,1⟩ plan2335 0 0 = true := by decide +kernel
theorem block2463_0_0 : evaluate ⟨4,9,1⟩ ⟨4,2,1⟩ plan2463 0 0 = true := by decide +kernel
theorem block2589_0_0 : evaluate ⟨4,9,1⟩ ⟨4,1,1⟩ plan2589 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
