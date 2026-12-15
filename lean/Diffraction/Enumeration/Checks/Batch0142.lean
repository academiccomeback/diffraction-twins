import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 5, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0657_1_1 : evaluate ⟨11,5,1⟩ ⟨8,2,1⟩ plan0657 1 1 = true := by decide +kernel
theorem block0883_0_0 : evaluate ⟨11,5,1⟩ ⟨4,4,1⟩ plan0883 0 0 = true := by decide +kernel
theorem block0884_0_0 : evaluate ⟨11,5,1⟩ ⟨9,2,1⟩ plan0884 0 0 = true := by decide +kernel
theorem block1104_0_0 : evaluate ⟨11,5,1⟩ ⟨5,5,1⟩ plan1104 0 0 = true := by decide +kernel
theorem block1109_0_0 : evaluate ⟨11,5,1⟩ ⟨8,1,1⟩ plan1109 0 0 = true := by decide +kernel
theorem block1162_0_0 : evaluate ⟨11,5,1⟩ ⟨3,4,1⟩ plan1162 0 0 = true := by decide +kernel
theorem block1163_0_0 : evaluate ⟨11,5,1⟩ ⟨10,2,1⟩ plan1163 0 0 = true := by decide +kernel
theorem block1567_0_0 : evaluate ⟨11,5,1⟩ ⟨11,2,1⟩ plan1567 0 0 = true := by decide +kernel
theorem block1605_0_0 : evaluate ⟨11,5,1⟩ ⟨4,5,1⟩ plan1605 0 0 = true := by decide +kernel
theorem block1613_0_0 : evaluate ⟨11,5,1⟩ ⟨9,1,1⟩ plan1613 0 0 = true := by decide +kernel
theorem block2060_0_0 : evaluate ⟨11,5,1⟩ ⟨3,5,1⟩ plan2060 0 0 = true := by decide +kernel
theorem block2066_0_0 : evaluate ⟨11,5,1⟩ ⟨10,1,1⟩ plan2066 0 0 = true := by decide +kernel
theorem block2435_0_0 : evaluate ⟨11,5,1⟩ ⟨11,1,1⟩ plan2435 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
