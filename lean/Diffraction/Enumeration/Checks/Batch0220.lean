import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0910_3_7 : evaluate ⟨11,3,2⟩ ⟨4,2,2⟩ plan0910 3 7 = true := by decide +kernel
theorem block0922_4_0 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 4 0 = true := by decide +kernel
theorem block0922_4_1 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 4 1 = true := by decide +kernel
theorem block0922_4_2 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 4 2 = true := by decide +kernel
theorem block0922_4_3 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 4 3 = true := by decide +kernel
theorem block0922_4_4 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 4 4 = true := by decide +kernel
theorem block0922_4_5 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 4 5 = true := by decide +kernel
theorem block0922_4_6 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 4 6 = true := by decide +kernel
theorem block0922_4_7 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 4 7 = true := by decide +kernel
theorem block0922_5_16 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 16 = true := by decide +kernel
theorem block0922_5_17 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 17 = true := by decide +kernel
theorem block0922_5_18 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 18 = true := by decide +kernel
theorem block0922_5_19 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 19 = true := by decide +kernel
theorem block0922_5_20 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 20 = true := by decide +kernel
theorem block0922_5_21 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 21 = true := by decide +kernel
theorem block0922_5_22 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 22 = true := by decide +kernel
theorem block0922_5_23 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 23 = true := by decide +kernel
theorem block0922_5_24 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 24 = true := by decide +kernel
theorem block0922_5_25 : evaluate ⟨11,3,2⟩ ⟨9,2,1⟩ plan0922 5 25 = true := by decide +kernel

end Diffraction.Enumeration.Checks
