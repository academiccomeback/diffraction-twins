import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (18, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0216_7_122 : evaluate ⟨18,2,2⟩ ⟨9,2,1⟩ plan0216 7 122 = true := by decide +kernel
theorem block0216_7_123 : evaluate ⟨18,2,2⟩ ⟨9,2,1⟩ plan0216 7 123 = true := by decide +kernel
theorem block0216_7_124 : evaluate ⟨18,2,2⟩ ⟨9,2,1⟩ plan0216 7 124 = true := by decide +kernel
theorem block0216_7_125 : evaluate ⟨18,2,2⟩ ⟨9,2,1⟩ plan0216 7 125 = true := by decide +kernel
theorem block0216_7_126 : evaluate ⟨18,2,2⟩ ⟨9,2,1⟩ plan0216 7 126 = true := by decide +kernel
theorem block0216_7_127 : evaluate ⟨18,2,2⟩ ⟨9,2,1⟩ plan0216 7 127 = true := by decide +kernel
theorem block0217_1_0 : evaluate ⟨18,2,2⟩ ⟨12,1,2⟩ plan0217 1 0 = true := by decide +kernel
theorem block0217_2_2 : evaluate ⟨18,2,2⟩ ⟨12,1,2⟩ plan0217 2 2 = true := by decide +kernel
theorem block0217_2_3 : evaluate ⟨18,2,2⟩ ⟨12,1,2⟩ plan0217 2 3 = true := by decide +kernel
theorem block0218_1_0 : evaluate ⟨18,2,2⟩ ⟨12,2,1⟩ plan0218 1 0 = true := by decide +kernel
theorem block0218_2_2 : evaluate ⟨18,2,2⟩ ⟨12,2,1⟩ plan0218 2 2 = true := by decide +kernel
theorem block0218_2_3 : evaluate ⟨18,2,2⟩ ⟨12,2,1⟩ plan0218 2 3 = true := by decide +kernel
theorem block0219_4_0 : evaluate ⟨18,2,2⟩ ⟨8,1,2⟩ plan0219 4 0 = true := by decide +kernel
theorem block0219_4_1 : evaluate ⟨18,2,2⟩ ⟨8,1,2⟩ plan0219 4 1 = true := by decide +kernel
theorem block0219_4_2 : evaluate ⟨18,2,2⟩ ⟨8,1,2⟩ plan0219 4 2 = true := by decide +kernel
theorem block0219_4_3 : evaluate ⟨18,2,2⟩ ⟨8,1,2⟩ plan0219 4 3 = true := by decide +kernel
theorem block0219_4_4 : evaluate ⟨18,2,2⟩ ⟨8,1,2⟩ plan0219 4 4 = true := by decide +kernel
theorem block0219_4_5 : evaluate ⟨18,2,2⟩ ⟨8,1,2⟩ plan0219 4 5 = true := by decide +kernel
theorem block0219_4_6 : evaluate ⟨18,2,2⟩ ⟨8,1,2⟩ plan0219 4 6 = true := by decide +kernel
theorem block0219_4_7 : evaluate ⟨18,2,2⟩ ⟨8,1,2⟩ plan0219 4 7 = true := by decide +kernel
theorem block0219_6_32 : evaluate ⟨18,2,2⟩ ⟨8,1,2⟩ plan0219 6 32 = true := by decide +kernel
theorem block0219_6_33 : evaluate ⟨18,2,2⟩ ⟨8,1,2⟩ plan0219 6 33 = true := by decide +kernel

end Diffraction.Enumeration.Checks
