import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (17, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0158_2_2 : evaluate ⟨17,2,2⟩ ⟨8,2,2⟩ plan0158 2 2 = true := by decide +kernel
theorem block0158_2_3 : evaluate ⟨17,2,2⟩ ⟨8,2,2⟩ plan0158 2 3 = true := by decide +kernel
theorem block0161_1_0 : evaluate ⟨17,2,2⟩ ⟨11,1,1⟩ plan0161 1 0 = true := by decide +kernel
theorem block0161_3_4 : evaluate ⟨17,2,2⟩ ⟨11,1,1⟩ plan0161 3 4 = true := by decide +kernel
theorem block0161_3_5 : evaluate ⟨17,2,2⟩ ⟨11,1,1⟩ plan0161 3 5 = true := by decide +kernel
theorem block0161_3_6 : evaluate ⟨17,2,2⟩ ⟨11,1,1⟩ plan0161 3 6 = true := by decide +kernel
theorem block0161_3_7 : evaluate ⟨17,2,2⟩ ⟨11,1,1⟩ plan0161 3 7 = true := by decide +kernel
theorem block0282_1_0 : evaluate ⟨17,2,2⟩ ⟨7,2,2⟩ plan0282 1 0 = true := by decide +kernel
theorem block0282_2_2 : evaluate ⟨17,2,2⟩ ⟨7,2,2⟩ plan0282 2 2 = true := by decide +kernel
theorem block0282_2_3 : evaluate ⟨17,2,2⟩ ⟨7,2,2⟩ plan0282 2 3 = true := by decide +kernel
theorem block0284_1_0 : evaluate ⟨17,2,2⟩ ⟨12,1,1⟩ plan0284 1 0 = true := by decide +kernel
theorem block0284_3_4 : evaluate ⟨17,2,2⟩ ⟨12,1,1⟩ plan0284 3 4 = true := by decide +kernel
theorem block0284_3_5 : evaluate ⟨17,2,2⟩ ⟨12,1,1⟩ plan0284 3 5 = true := by decide +kernel
theorem block0284_3_6 : evaluate ⟨17,2,2⟩ ⟨12,1,1⟩ plan0284 3 6 = true := by decide +kernel
theorem block0284_3_7 : evaluate ⟨17,2,2⟩ ⟨12,1,1⟩ plan0284 3 7 = true := by decide +kernel
theorem block0332_1_0 : evaluate ⟨17,2,2⟩ ⟨10,1,2⟩ plan0332 1 0 = true := by decide +kernel
theorem block0332_2_2 : evaluate ⟨17,2,2⟩ ⟨10,1,2⟩ plan0332 2 2 = true := by decide +kernel
theorem block0332_2_3 : evaluate ⟨17,2,2⟩ ⟨10,1,2⟩ plan0332 2 3 = true := by decide +kernel
theorem block0333_1_0 : evaluate ⟨17,2,2⟩ ⟨10,2,1⟩ plan0333 1 0 = true := by decide +kernel
theorem block0333_2_2 : evaluate ⟨17,2,2⟩ ⟨10,2,1⟩ plan0333 2 2 = true := by decide +kernel
theorem block0333_2_3 : evaluate ⟨17,2,2⟩ ⟨10,2,1⟩ plan0333 2 3 = true := by decide +kernel
theorem block0335_5_0 : evaluate ⟨17,2,2⟩ ⟨9,1,2⟩ plan0335 5 0 = true := by decide +kernel
theorem block0335_5_1 : evaluate ⟨17,2,2⟩ ⟨9,1,2⟩ plan0335 5 1 = true := by decide +kernel

end Diffraction.Enumeration.Checks
