import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 10, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0850_5_10 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 5 10 = true := by decide +kernel
theorem block0850_5_11 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 5 11 = true := by decide +kernel
theorem block0850_6_24 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 6 24 = true := by decide +kernel
theorem block0850_6_25 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 6 25 = true := by decide +kernel
theorem block0850_5_13 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 5 13 = true := by decide +kernel
theorem block0850_4_7 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 4 7 = true := by decide +kernel
theorem block0850_4_8 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 4 8 = true := by decide +kernel
theorem block0850_5_18 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 5 18 = true := by decide +kernel
theorem block0850_5_19 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 5 19 = true := by decide +kernel
theorem block0850_5_20 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 5 20 = true := by decide +kernel
theorem block0850_5_21 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 5 21 = true := by decide +kernel
theorem block0850_4_11 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 4 11 = true := by decide +kernel
theorem block0850_3_6 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 3 6 = true := by decide +kernel
theorem block0850_4_14 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 4 14 = true := by decide +kernel
theorem block0850_4_15 : evaluate ⟨5,10,1⟩ ⟨4,6,1⟩ plan0850 4 15 = true := by decide +kernel
theorem block1042_3_0 : evaluate ⟨5,10,1⟩ ⟨3,6,1⟩ plan1042 3 0 = true := by decide +kernel
theorem block1042_3_1 : evaluate ⟨5,10,1⟩ ⟨3,6,1⟩ plan1042 3 1 = true := by decide +kernel
theorem block1042_4_4 : evaluate ⟨5,10,1⟩ ⟨3,6,1⟩ plan1042 4 4 = true := by decide +kernel
theorem block1042_4_5 : evaluate ⟨5,10,1⟩ ⟨3,6,1⟩ plan1042 4 5 = true := by decide +kernel
theorem block1042_4_6 : evaluate ⟨5,10,1⟩ ⟨3,6,1⟩ plan1042 4 6 = true := by decide +kernel
theorem block1042_4_7 : evaluate ⟨5,10,1⟩ ⟨3,6,1⟩ plan1042 4 7 = true := by decide +kernel
theorem block1042_4_8 : evaluate ⟨5,10,1⟩ ⟨3,6,1⟩ plan1042 4 8 = true := by decide +kernel
theorem block1042_4_9 : evaluate ⟨5,10,1⟩ ⟨3,6,1⟩ plan1042 4 9 = true := by decide +kernel
theorem block1042_4_10 : evaluate ⟨5,10,1⟩ ⟨3,6,1⟩ plan1042 4 10 = true := by decide +kernel

end Diffraction.Enumeration.Checks
