import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0464_8_63 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 8 63 = true := by decide +kernel
theorem block0464_6_16 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 6 16 = true := by decide +kernel
theorem block0464_6_17 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 6 17 = true := by decide +kernel
theorem block0464_7_36 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 7 36 = true := by decide +kernel
theorem block0464_7_37 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 7 37 = true := by decide +kernel
theorem block0464_7_38 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 7 38 = true := by decide +kernel
theorem block0464_8_78 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 8 78 = true := by decide +kernel
theorem block0464_8_79 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 8 79 = true := by decide +kernel
theorem block0464_6_20 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 6 20 = true := by decide +kernel
theorem block0464_6_21 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 6 21 = true := by decide +kernel
theorem block0464_7_44 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 7 44 = true := by decide +kernel
theorem block0464_8_90 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 8 90 = true := by decide +kernel
theorem block0464_8_91 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 8 91 = true := by decide +kernel
theorem block0464_7_46 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 7 46 = true := by decide +kernel
theorem block0464_8_94 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 8 94 = true := by decide +kernel
theorem block0464_8_95 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 8 95 = true := by decide +kernel
theorem block0464_7_48 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 7 48 = true := by decide +kernel
theorem block0464_7_49 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 7 49 = true := by decide +kernel
theorem block0464_7_50 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 7 50 = true := by decide +kernel
theorem block0464_8_102 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 8 102 = true := by decide +kernel
theorem block0464_8_103 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 8 103 = true := by decide +kernel
theorem block0464_7_52 : evaluate ⟨8,3,3⟩ ⟨5,2,2⟩ plan0464 7 52 = true := by decide +kernel

end Diffraction.Enumeration.Checks
