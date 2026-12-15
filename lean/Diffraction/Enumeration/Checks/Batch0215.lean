import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0044_2_2 : evaluate ⟨11,3,2⟩ ⟨8,3,2⟩ plan0044 2 2 = true := by decide +kernel
theorem block0044_2_3 : evaluate ⟨11,3,2⟩ ⟨8,3,2⟩ plan0044 2 3 = true := by decide +kernel
theorem block0045_1_0 : evaluate ⟨11,3,2⟩ ⟨5,1,1⟩ plan0045 1 0 = true := by decide +kernel
theorem block0045_3_4 : evaluate ⟨11,3,2⟩ ⟨5,1,1⟩ plan0045 3 4 = true := by decide +kernel
theorem block0045_3_5 : evaluate ⟨11,3,2⟩ ⟨5,1,1⟩ plan0045 3 5 = true := by decide +kernel
theorem block0045_3_6 : evaluate ⟨11,3,2⟩ ⟨5,1,1⟩ plan0045 3 6 = true := by decide +kernel
theorem block0045_3_7 : evaluate ⟨11,3,2⟩ ⟨5,1,1⟩ plan0045 3 7 = true := by decide +kernel
theorem block0094_0_0 : evaluate ⟨11,3,2⟩ ⟨7,3,2⟩ plan0094 0 0 = true := by decide +kernel
theorem block0095_1_0 : evaluate ⟨11,3,2⟩ ⟨6,1,1⟩ plan0095 1 0 = true := by decide +kernel
theorem block0095_4_8 : evaluate ⟨11,3,2⟩ ⟨6,1,1⟩ plan0095 4 8 = true := by decide +kernel
theorem block0095_4_9 : evaluate ⟨11,3,2⟩ ⟨6,1,1⟩ plan0095 4 9 = true := by decide +kernel
theorem block0095_3_5 : evaluate ⟨11,3,2⟩ ⟨6,1,1⟩ plan0095 3 5 = true := by decide +kernel
theorem block0095_3_6 : evaluate ⟨11,3,2⟩ ⟨6,1,1⟩ plan0095 3 6 = true := by decide +kernel
theorem block0095_3_7 : evaluate ⟨11,3,2⟩ ⟨6,1,1⟩ plan0095 3 7 = true := by decide +kernel
theorem block0101_0_0 : evaluate ⟨11,3,2⟩ ⟨10,2,2⟩ plan0101 0 0 = true := by decide +kernel
theorem block0105_0_0 : evaluate ⟨11,3,2⟩ ⟨3,2,1⟩ plan0105 0 0 = true := by decide +kernel
theorem block0151_0_0 : evaluate ⟨11,3,2⟩ ⟨9,2,2⟩ plan0151 0 0 = true := by decide +kernel
theorem block0156_1_0 : evaluate ⟨11,3,2⟩ ⟨4,2,1⟩ plan0156 1 0 = true := by decide +kernel
theorem block0156_2_2 : evaluate ⟨11,3,2⟩ ⟨4,2,1⟩ plan0156 2 2 = true := by decide +kernel
theorem block0156_2_3 : evaluate ⟨11,3,2⟩ ⟨4,2,1⟩ plan0156 2 3 = true := by decide +kernel
theorem block0226_0_0 : evaluate ⟨11,3,2⟩ ⟨8,2,2⟩ plan0226 0 0 = true := by decide +kernel
theorem block0237_2_0 : evaluate ⟨11,3,2⟩ ⟨5,2,1⟩ plan0237 2 0 = true := by decide +kernel
theorem block0237_2_1 : evaluate ⟨11,3,2⟩ ⟨5,2,1⟩ plan0237 2 1 = true := by decide +kernel
theorem block0237_3_4 : evaluate ⟨11,3,2⟩ ⟨5,2,1⟩ plan0237 3 4 = true := by decide +kernel
theorem block0237_3_5 : evaluate ⟨11,3,2⟩ ⟨5,2,1⟩ plan0237 3 5 = true := by decide +kernel

end Diffraction.Enumeration.Checks
