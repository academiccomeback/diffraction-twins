import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (16, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0009_1_0 : evaluate ⟨16,2,2⟩ ⟨4,1,1⟩ plan0009 1 0 = true := by decide +kernel
theorem block0009_2_2 : evaluate ⟨16,2,2⟩ ⟨4,1,1⟩ plan0009 2 2 = true := by decide +kernel
theorem block0009_2_3 : evaluate ⟨16,2,2⟩ ⟨4,1,1⟩ plan0009 2 3 = true := by decide +kernel
theorem block0014_0_0 : evaluate ⟨16,2,2⟩ ⟨13,2,2⟩ plan0014 0 0 = true := by decide +kernel
theorem block0015_1_0 : evaluate ⟨16,2,2⟩ ⟨5,1,1⟩ plan0015 1 0 = true := by decide +kernel
theorem block0015_2_2 : evaluate ⟨16,2,2⟩ ⟨5,1,1⟩ plan0015 2 2 = true := by decide +kernel
theorem block0015_2_3 : evaluate ⟨16,2,2⟩ ⟨5,1,1⟩ plan0015 2 3 = true := by decide +kernel
theorem block0025_0_0 : evaluate ⟨16,2,2⟩ ⟨12,2,2⟩ plan0025 0 0 = true := by decide +kernel
theorem block0026_1_0 : evaluate ⟨16,2,2⟩ ⟨6,1,1⟩ plan0026 1 0 = true := by decide +kernel
theorem block0026_3_4 : evaluate ⟨16,2,2⟩ ⟨6,1,1⟩ plan0026 3 4 = true := by decide +kernel
theorem block0026_3_5 : evaluate ⟨16,2,2⟩ ⟨6,1,1⟩ plan0026 3 5 = true := by decide +kernel
theorem block0026_2_3 : evaluate ⟨16,2,2⟩ ⟨6,1,1⟩ plan0026 2 3 = true := by decide +kernel
theorem block0042_0_0 : evaluate ⟨16,2,2⟩ ⟨11,2,2⟩ plan0042 0 0 = true := by decide +kernel
theorem block0043_1_0 : evaluate ⟨16,2,2⟩ ⟨7,1,1⟩ plan0043 1 0 = true := by decide +kernel
theorem block0043_3_4 : evaluate ⟨16,2,2⟩ ⟨7,1,1⟩ plan0043 3 4 = true := by decide +kernel
theorem block0043_3_5 : evaluate ⟨16,2,2⟩ ⟨7,1,1⟩ plan0043 3 5 = true := by decide +kernel
theorem block0043_2_3 : evaluate ⟨16,2,2⟩ ⟨7,1,1⟩ plan0043 2 3 = true := by decide +kernel
theorem block0067_0_0 : evaluate ⟨16,2,2⟩ ⟨10,2,2⟩ plan0067 0 0 = true := by decide +kernel
theorem block0069_1_0 : evaluate ⟨16,2,2⟩ ⟨8,1,1⟩ plan0069 1 0 = true := by decide +kernel
theorem block0069_3_4 : evaluate ⟨16,2,2⟩ ⟨8,1,1⟩ plan0069 3 4 = true := by decide +kernel
theorem block0069_3_5 : evaluate ⟨16,2,2⟩ ⟨8,1,1⟩ plan0069 3 5 = true := by decide +kernel
theorem block0069_3_6 : evaluate ⟨16,2,2⟩ ⟨8,1,1⟩ plan0069 3 6 = true := by decide +kernel
theorem block0069_3_7 : evaluate ⟨16,2,2⟩ ⟨8,1,1⟩ plan0069 3 7 = true := by decide +kernel
theorem block0111_0_0 : evaluate ⟨16,2,2⟩ ⟨9,2,2⟩ plan0111 0 0 = true := by decide +kernel
theorem block0116_1_0 : evaluate ⟨16,2,2⟩ ⟨9,1,1⟩ plan0116 1 0 = true := by decide +kernel
theorem block0116_3_4 : evaluate ⟨16,2,2⟩ ⟨9,1,1⟩ plan0116 3 4 = true := by decide +kernel
theorem block0116_3_5 : evaluate ⟨16,2,2⟩ ⟨9,1,1⟩ plan0116 3 5 = true := by decide +kernel

end Diffraction.Enumeration.Checks
