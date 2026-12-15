import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (16, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0506_3_1 : evaluate ⟨16,2,2⟩ ⟨8,1,2⟩ plan0506 3 1 = true := by decide +kernel
theorem block0506_3_2 : evaluate ⟨16,2,2⟩ ⟨8,1,2⟩ plan0506 3 2 = true := by decide +kernel
theorem block0506_3_3 : evaluate ⟨16,2,2⟩ ⟨8,1,2⟩ plan0506 3 3 = true := by decide +kernel
theorem block0506_4_8 : evaluate ⟨16,2,2⟩ ⟨8,1,2⟩ plan0506 4 8 = true := by decide +kernel
theorem block0506_4_9 : evaluate ⟨16,2,2⟩ ⟨8,1,2⟩ plan0506 4 9 = true := by decide +kernel
theorem block0506_4_10 : evaluate ⟨16,2,2⟩ ⟨8,1,2⟩ plan0506 4 10 = true := by decide +kernel
theorem block0506_4_11 : evaluate ⟨16,2,2⟩ ⟨8,1,2⟩ plan0506 4 11 = true := by decide +kernel
theorem block0506_4_12 : evaluate ⟨16,2,2⟩ ⟨8,1,2⟩ plan0506 4 12 = true := by decide +kernel
theorem block0506_4_13 : evaluate ⟨16,2,2⟩ ⟨8,1,2⟩ plan0506 4 13 = true := by decide +kernel
theorem block0506_4_14 : evaluate ⟨16,2,2⟩ ⟨8,1,2⟩ plan0506 4 14 = true := by decide +kernel
theorem block0506_4_15 : evaluate ⟨16,2,2⟩ ⟨8,1,2⟩ plan0506 4 15 = true := by decide +kernel
theorem block0507_3_0 : evaluate ⟨16,2,2⟩ ⟨8,2,1⟩ plan0507 3 0 = true := by decide +kernel
theorem block0507_3_1 : evaluate ⟨16,2,2⟩ ⟨8,2,1⟩ plan0507 3 1 = true := by decide +kernel
theorem block0507_3_2 : evaluate ⟨16,2,2⟩ ⟨8,2,1⟩ plan0507 3 2 = true := by decide +kernel
theorem block0507_3_3 : evaluate ⟨16,2,2⟩ ⟨8,2,1⟩ plan0507 3 3 = true := by decide +kernel
theorem block0507_4_8 : evaluate ⟨16,2,2⟩ ⟨8,2,1⟩ plan0507 4 8 = true := by decide +kernel
theorem block0507_4_9 : evaluate ⟨16,2,2⟩ ⟨8,2,1⟩ plan0507 4 9 = true := by decide +kernel
theorem block0507_4_10 : evaluate ⟨16,2,2⟩ ⟨8,2,1⟩ plan0507 4 10 = true := by decide +kernel
theorem block0507_4_11 : evaluate ⟨16,2,2⟩ ⟨8,2,1⟩ plan0507 4 11 = true := by decide +kernel
theorem block0507_4_12 : evaluate ⟨16,2,2⟩ ⟨8,2,1⟩ plan0507 4 12 = true := by decide +kernel
theorem block0507_4_13 : evaluate ⟨16,2,2⟩ ⟨8,2,1⟩ plan0507 4 13 = true := by decide +kernel
theorem block0507_4_14 : evaluate ⟨16,2,2⟩ ⟨8,2,1⟩ plan0507 4 14 = true := by decide +kernel

end Diffraction.Enumeration.Checks
