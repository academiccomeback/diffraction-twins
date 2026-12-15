import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0262_3_4 : evaluate ⟨8,3,3⟩ ⟨4,1,2⟩ plan0262 3 4 = true := by decide +kernel
theorem block0262_3_5 : evaluate ⟨8,3,3⟩ ⟨4,1,2⟩ plan0262 3 5 = true := by decide +kernel
theorem block0262_3_6 : evaluate ⟨8,3,3⟩ ⟨4,1,2⟩ plan0262 3 6 = true := by decide +kernel
theorem block0262_3_7 : evaluate ⟨8,3,3⟩ ⟨4,1,2⟩ plan0262 3 7 = true := by decide +kernel
theorem block0263_3_0 : evaluate ⟨8,3,3⟩ ⟨4,2,1⟩ plan0263 3 0 = true := by decide +kernel
theorem block0263_3_1 : evaluate ⟨8,3,3⟩ ⟨4,2,1⟩ plan0263 3 1 = true := by decide +kernel
theorem block0263_2_1 : evaluate ⟨8,3,3⟩ ⟨4,2,1⟩ plan0263 2 1 = true := by decide +kernel
theorem block0263_3_4 : evaluate ⟨8,3,3⟩ ⟨4,2,1⟩ plan0263 3 4 = true := by decide +kernel
theorem block0263_3_5 : evaluate ⟨8,3,3⟩ ⟨4,2,1⟩ plan0263 3 5 = true := by decide +kernel
theorem block0263_3_6 : evaluate ⟨8,3,3⟩ ⟨4,2,1⟩ plan0263 3 6 = true := by decide +kernel
theorem block0263_3_7 : evaluate ⟨8,3,3⟩ ⟨4,2,1⟩ plan0263 3 7 = true := by decide +kernel
theorem block0462_4_0 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 4 0 = true := by decide +kernel
theorem block0462_4_1 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 4 1 = true := by decide +kernel
theorem block0462_4_2 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 4 2 = true := by decide +kernel
theorem block0462_5_6 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 5 6 = true := by decide +kernel
theorem block0462_5_7 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 5 7 = true := by decide +kernel
theorem block0462_4_4 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 4 4 = true := by decide +kernel
theorem block0462_4_5 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 4 5 = true := by decide +kernel
theorem block0462_4_6 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 4 6 = true := by decide +kernel
theorem block0462_4_7 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 4 7 = true := by decide +kernel
theorem block0462_4_8 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 4 8 = true := by decide +kernel

end Diffraction.Enumeration.Checks
