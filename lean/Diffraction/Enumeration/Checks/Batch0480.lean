import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0462_4_9 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 4 9 = true := by decide +kernel
theorem block0462_4_10 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 4 10 = true := by decide +kernel
theorem block0462_4_11 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 4 11 = true := by decide +kernel
theorem block0462_5_24 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 5 24 = true := by decide +kernel
theorem block0462_5_25 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 5 25 = true := by decide +kernel
theorem block0462_4_13 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 4 13 = true := by decide +kernel
theorem block0462_4_14 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 4 14 = true := by decide +kernel
theorem block0462_5_30 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 5 30 = true := by decide +kernel
theorem block0462_5_31 : evaluate ⟨8,3,3⟩ ⟨3,2,2⟩ plan0462 5 31 = true := by decide +kernel
theorem block0463_6_0 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 6 0 = true := by decide +kernel
theorem block0463_6_1 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 6 1 = true := by decide +kernel
theorem block0463_6_2 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 6 2 = true := by decide +kernel
theorem block0463_7_6 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 7 6 = true := by decide +kernel
theorem block0463_8_14 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 8 14 = true := by decide +kernel
theorem block0463_8_15 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 8 15 = true := by decide +kernel
theorem block0463_6_4 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 6 4 = true := by decide +kernel
theorem block0463_6_5 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 6 5 = true := by decide +kernel
theorem block0463_7_12 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 7 12 = true := by decide +kernel
theorem block0463_7_13 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 7 13 = true := by decide +kernel
theorem block0463_7_14 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 7 14 = true := by decide +kernel
theorem block0463_7_15 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 7 15 = true := by decide +kernel
theorem block0463_6_8 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 6 8 = true := by decide +kernel
theorem block0463_7_18 : evaluate ⟨8,3,3⟩ ⟨4,2,2⟩ plan0463 7 18 = true := by decide +kernel

end Diffraction.Enumeration.Checks
