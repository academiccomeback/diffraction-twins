import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 10, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0849_4_1 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 4 1 = true := by decide +kernel
theorem block0849_4_2 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 4 2 = true := by decide +kernel
theorem block0849_4_3 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 4 3 = true := by decide +kernel
theorem block0849_4_4 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 4 4 = true := by decide +kernel
theorem block0849_5_10 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 5 10 = true := by decide +kernel
theorem block0849_5_11 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 5 11 = true := by decide +kernel
theorem block0849_6_24 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 6 24 = true := by decide +kernel
theorem block0849_6_25 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 6 25 = true := by decide +kernel
theorem block0849_5_13 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 5 13 = true := by decide +kernel
theorem block0849_4_7 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 4 7 = true := by decide +kernel
theorem block0849_4_8 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 4 8 = true := by decide +kernel
theorem block0849_5_18 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 5 18 = true := by decide +kernel
theorem block0849_5_19 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 5 19 = true := by decide +kernel
theorem block0849_5_20 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 5 20 = true := by decide +kernel
theorem block0849_5_21 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 5 21 = true := by decide +kernel
theorem block0849_4_11 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 4 11 = true := by decide +kernel
theorem block0849_4_12 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 4 12 = true := by decide +kernel
theorem block0849_4_13 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 4 13 = true := by decide +kernel
theorem block0849_4_14 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 4 14 = true := by decide +kernel
theorem block0849_4_15 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 4 15 = true := by decide +kernel
theorem block0850_2_0 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 2 0 = true := by decide +kernel
theorem block0850_4_4 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 4 4 = true := by decide +kernel

end Diffraction.Enumeration.Checks
