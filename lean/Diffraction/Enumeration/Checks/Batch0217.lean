import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0498_2_2 : evaluate ⟨11,3,2⟩ ⟨6,2,2⟩ plan0498 2 2 = true := by decide +kernel
theorem block0498_2_3 : evaluate ⟨11,3,2⟩ ⟨6,2,2⟩ plan0498 2 3 = true := by decide +kernel
theorem block0512_3_0 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 3 0 = true := by decide +kernel
theorem block0512_3_1 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 3 1 = true := by decide +kernel
theorem block0512_3_2 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 3 2 = true := by decide +kernel
theorem block0512_3_3 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 3 3 = true := by decide +kernel
theorem block0512_5_16 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 16 = true := by decide +kernel
theorem block0512_5_17 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 17 = true := by decide +kernel
theorem block0512_5_18 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 18 = true := by decide +kernel
theorem block0512_5_19 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 19 = true := by decide +kernel
theorem block0512_5_20 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 20 = true := by decide +kernel
theorem block0512_5_21 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 21 = true := by decide +kernel
theorem block0512_5_22 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 22 = true := by decide +kernel
theorem block0512_5_23 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 23 = true := by decide +kernel
theorem block0512_5_24 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 24 = true := by decide +kernel
theorem block0512_5_25 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 25 = true := by decide +kernel
theorem block0512_5_26 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 26 = true := by decide +kernel
theorem block0512_5_27 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 27 = true := by decide +kernel
theorem block0512_5_28 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 28 = true := by decide +kernel
theorem block0512_5_29 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 29 = true := by decide +kernel
theorem block0512_5_30 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 30 = true := by decide +kernel

end Diffraction.Enumeration.Checks
