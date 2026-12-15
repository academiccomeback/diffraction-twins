import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (16, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0116_2_3 : evaluate ⟨16,2,2⟩ ⟨9,1,1⟩ plan0116 2 3 = true := by decide +kernel
theorem block0169_0_0 : evaluate ⟨16,2,2⟩ ⟨8,2,2⟩ plan0169 0 0 = true := by decide +kernel
theorem block0172_1_0 : evaluate ⟨16,2,2⟩ ⟨10,1,1⟩ plan0172 1 0 = true := by decide +kernel
theorem block0172_2_2 : evaluate ⟨16,2,2⟩ ⟨10,1,1⟩ plan0172 2 2 = true := by decide +kernel
theorem block0172_2_3 : evaluate ⟨16,2,2⟩ ⟨10,1,1⟩ plan0172 2 3 = true := by decide +kernel
theorem block0377_0_0 : evaluate ⟨16,2,2⟩ ⟨7,2,2⟩ plan0377 0 0 = true := by decide +kernel
theorem block0381_1_0 : evaluate ⟨16,2,2⟩ ⟨11,1,1⟩ plan0381 1 0 = true := by decide +kernel
theorem block0381_2_2 : evaluate ⟨16,2,2⟩ ⟨11,1,1⟩ plan0381 2 2 = true := by decide +kernel
theorem block0381_2_3 : evaluate ⟨16,2,2⟩ ⟨11,1,1⟩ plan0381 2 3 = true := by decide +kernel
theorem block0500_4_0 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 4 0 = true := by decide +kernel
theorem block0500_4_1 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 4 1 = true := by decide +kernel
theorem block0500_4_2 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 4 2 = true := by decide +kernel
theorem block0500_4_3 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 4 3 = true := by decide +kernel
theorem block0500_4_4 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 4 4 = true := by decide +kernel
theorem block0500_4_5 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 4 5 = true := by decide +kernel
theorem block0500_4_6 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 4 6 = true := by decide +kernel
theorem block0500_4_7 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 4 7 = true := by decide +kernel
theorem block0500_5_16 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 16 = true := by decide +kernel
theorem block0500_5_17 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 17 = true := by decide +kernel
theorem block0500_5_18 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 18 = true := by decide +kernel
theorem block0500_5_19 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 19 = true := by decide +kernel
theorem block0500_5_20 : evaluate ⟨16,2,2⟩ ⟨9,1,2⟩ plan0500 5 20 = true := by decide +kernel

end Diffraction.Enumeration.Checks
