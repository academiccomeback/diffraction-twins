import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1198_2_3 : evaluate ⟨11,3,2⟩ ⟨5,3,1⟩ plan1198 2 3 = true := by decide +kernel
theorem block1210_1_0 : evaluate ⟨11,3,2⟩ ⟨8,1,2⟩ plan1210 1 0 = true := by decide +kernel
theorem block1210_3_4 : evaluate ⟨11,3,2⟩ ⟨8,1,2⟩ plan1210 3 4 = true := by decide +kernel
theorem block1210_3_5 : evaluate ⟨11,3,2⟩ ⟨8,1,2⟩ plan1210 3 5 = true := by decide +kernel
theorem block1210_2_3 : evaluate ⟨11,3,2⟩ ⟨8,1,2⟩ plan1210 2 3 = true := by decide +kernel
theorem block1261_0_0 : evaluate ⟨11,3,2⟩ ⟨4,3,2⟩ plan1261 0 0 = true := by decide +kernel
theorem block1270_0_0 : evaluate ⟨11,3,2⟩ ⟨9,1,1⟩ plan1270 0 0 = true := by decide +kernel
theorem block1298_0_0 : evaluate ⟨11,3,2⟩ ⟨9,1,2⟩ plan1298 0 0 = true := by decide +kernel
theorem block1302_0_0 : evaluate ⟨11,3,2⟩ ⟨4,3,1⟩ plan1302 0 0 = true := by decide +kernel
theorem block1474_0_0 : evaluate ⟨11,3,2⟩ ⟨10,1,2⟩ plan1474 0 0 = true := by decide +kernel
theorem block1488_0_0 : evaluate ⟨11,3,2⟩ ⟨3,3,1⟩ plan1488 0 0 = true := by decide +kernel
theorem block1566_0_0 : evaluate ⟨11,3,2⟩ ⟨11,2,1⟩ plan1566 0 0 = true := by decide +kernel
theorem block1853_0_0 : evaluate ⟨11,3,2⟩ ⟨3,3,2⟩ plan1853 0 0 = true := by decide +kernel
theorem block1864_0_0 : evaluate ⟨11,3,2⟩ ⟨10,1,1⟩ plan1864 0 0 = true := by decide +kernel
theorem block2381_0_0 : evaluate ⟨11,3,2⟩ ⟨11,1,1⟩ plan2381 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
