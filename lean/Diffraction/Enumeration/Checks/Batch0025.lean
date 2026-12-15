import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 10, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1321_0_0 : evaluate ⟨4,10,1⟩ ⟨4,7,1⟩ plan1321 0 0 = true := by decide +kernel
theorem block1606_0_0 : evaluate ⟨4,10,1⟩ ⟨4,6,1⟩ plan1606 0 0 = true := by decide +kernel
theorem block1630_0_0 : evaluate ⟨4,10,1⟩ ⟨3,2,1⟩ plan1630 0 0 = true := by decide +kernel
theorem block1631_0_0 : evaluate ⟨4,10,1⟩ ⟨3,3,1⟩ plan1631 0 0 = true := by decide +kernel
theorem block1632_0_0 : evaluate ⟨4,10,1⟩ ⟨3,4,1⟩ plan1632 0 0 = true := by decide +kernel
theorem block1633_0_0 : evaluate ⟨4,10,1⟩ ⟨3,5,1⟩ plan1633 0 0 = true := by decide +kernel
theorem block1634_0_0 : evaluate ⟨4,10,1⟩ ⟨3,6,1⟩ plan1634 0 0 = true := by decide +kernel
theorem block1635_0_0 : evaluate ⟨4,10,1⟩ ⟨3,7,1⟩ plan1635 0 0 = true := by decide +kernel
theorem block1636_0_0 : evaluate ⟨4,10,1⟩ ⟨3,8,1⟩ plan1636 0 0 = true := by decide +kernel
theorem block1637_0_0 : evaluate ⟨4,10,1⟩ ⟨3,9,1⟩ plan1637 0 0 = true := by decide +kernel
theorem block1859_0_0 : evaluate ⟨4,10,1⟩ ⟨4,5,1⟩ plan1859 0 0 = true := by decide +kernel
theorem block2061_0_0 : evaluate ⟨4,10,1⟩ ⟨4,4,1⟩ plan2061 0 0 = true := by decide +kernel
theorem block2252_0_0 : evaluate ⟨4,10,1⟩ ⟨4,3,1⟩ plan2252 0 0 = true := by decide +kernel
theorem block2402_0_0 : evaluate ⟨4,10,1⟩ ⟨4,2,1⟩ plan2402 0 0 = true := by decide +kernel
theorem block2542_0_0 : evaluate ⟨4,10,1⟩ ⟨4,1,1⟩ plan2542 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
