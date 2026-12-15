import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0922_5_26 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 26 = true := by decide +kernel
theorem block0922_5_27 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 27 = true := by decide +kernel
theorem block0922_5_28 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 28 = true := by decide +kernel
theorem block0922_5_29 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 29 = true := by decide +kernel
theorem block0922_5_30 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 30 = true := by decide +kernel
theorem block0922_5_31 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 31 = true := by decide +kernel
theorem block0962_0_0 : evaluate ⟨11,3,2⟩ ⟨7,3,1⟩ plan0962 0 0 = true := by decide +kernel
theorem block0976_1_0 : evaluate ⟨11,3,2⟩ ⟨6,1,2⟩ plan0976 1 0 = true := by decide +kernel
theorem block0976_1_1 : evaluate ⟨11,3,2⟩ ⟨6,1,2⟩ plan0976 1 1 = true := by decide +kernel
theorem block1082_1_0 : evaluate ⟨11,3,2⟩ ⟨6,3,1⟩ plan1082 1 0 = true := by decide +kernel
theorem block1082_1_1 : evaluate ⟨11,3,2⟩ ⟨6,3,1⟩ plan1082 1 1 = true := by decide +kernel
theorem block1087_1_0 : evaluate ⟨11,3,2⟩ ⟨7,1,2⟩ plan1087 1 0 = true := by decide +kernel
theorem block1087_2_2 : evaluate ⟨11,3,2⟩ ⟨7,1,2⟩ plan1087 2 2 = true := by decide +kernel
theorem block1087_2_3 : evaluate ⟨11,3,2⟩ ⟨7,1,2⟩ plan1087 2 3 = true := by decide +kernel
theorem block1178_2_0 : evaluate ⟨11,3,2⟩ ⟨3,2,2⟩ plan1178 2 0 = true := by decide +kernel
theorem block1178_2_1 : evaluate ⟨11,3,2⟩ ⟨3,2,2⟩ plan1178 2 1 = true := by decide +kernel
theorem block1178_3_4 : evaluate ⟨11,3,2⟩ ⟨3,2,2⟩ plan1178 3 4 = true := by decide +kernel
theorem block1178_3_5 : evaluate ⟨11,3,2⟩ ⟨3,2,2⟩ plan1178 3 5 = true := by decide +kernel
theorem block1178_3_6 : evaluate ⟨11,3,2⟩ ⟨3,2,2⟩ plan1178 3 6 = true := by decide +kernel

end Diffraction.Enumeration.Checks
