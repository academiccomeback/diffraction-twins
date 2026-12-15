import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (14, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0966_0_0 : evaluate ⟨14,2,2⟩ ⟨13,2,1⟩ plan0966 0 0 = true := by decide +kernel
theorem block0977_0_0 : evaluate ⟨14,2,2⟩ ⟨3,1,2⟩ plan0977 0 0 = true := by decide +kernel
theorem block0978_0_0 : evaluate ⟨14,2,2⟩ ⟨3,2,1⟩ plan0978 0 0 = true := by decide +kernel
theorem block1244_0_0 : evaluate ⟨14,2,2⟩ ⟨5,2,2⟩ plan1244 0 0 = true := by decide +kernel
theorem block1255_0_0 : evaluate ⟨14,2,2⟩ ⟨11,1,1⟩ plan1255 0 0 = true := by decide +kernel
theorem block1592_0_0 : evaluate ⟨14,2,2⟩ ⟨4,2,2⟩ plan1592 0 0 = true := by decide +kernel
theorem block1596_0_0 : evaluate ⟨14,2,2⟩ ⟨12,1,1⟩ plan1596 0 0 = true := by decide +kernel
theorem block1946_0_0 : evaluate ⟨14,2,2⟩ ⟨3,2,2⟩ plan1946 0 0 = true := by decide +kernel
theorem block1965_0_0 : evaluate ⟨14,2,2⟩ ⟨13,1,1⟩ plan1965 0 0 = true := by decide +kernel
theorem block2283_0_0 : evaluate ⟨14,2,2⟩ ⟨14,1,1⟩ plan2283 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
