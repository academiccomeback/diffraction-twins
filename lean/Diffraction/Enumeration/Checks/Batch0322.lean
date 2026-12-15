import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 9, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1589_0_0 : evaluate ⟨4,9,2⟩ ⟨4,3,1⟩ plan1589 0 0 = true := by decide +kernel
theorem block1719_0_0 : evaluate ⟨4,9,2⟩ ⟨4,2,1⟩ plan1719 0 0 = true := by decide +kernel
theorem block1789_0_0 : evaluate ⟨4,9,2⟩ ⟨3,9,1⟩ plan1789 0 0 = true := by decide +kernel
theorem block1798_0_0 : evaluate ⟨4,9,2⟩ ⟨3,1,2⟩ plan1798 0 0 = true := by decide +kernel
theorem block1888_0_0 : evaluate ⟨4,9,2⟩ ⟨4,1,1⟩ plan1888 0 0 = true := by decide +kernel
theorem block2005_0_0 : evaluate ⟨4,9,2⟩ ⟨4,2,2⟩ plan2005 0 0 = true := by decide +kernel
theorem block2425_0_0 : evaluate ⟨4,9,2⟩ ⟨4,1,2⟩ plan2425 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
