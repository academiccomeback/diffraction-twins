import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 11, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0409_5_21 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 5 21 = true := by decide +kernel
theorem block0409_4_11 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 4 11 = true := by decide +kernel
theorem block0409_3_6 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 3 6 = true := by decide +kernel
theorem block0409_4_14 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 4 14 = true := by decide +kernel
theorem block0409_4_15 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 4 15 = true := by decide +kernel
theorem block0447_0_0 : evaluate ⟨5,11,1⟩ ⟨5,7,1⟩ plan0447 0 0 = true := by decide +kernel
theorem block0454_5_0 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 0 = true := by decide +kernel
theorem block0454_5_1 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 1 = true := by decide +kernel
theorem block0454_5_2 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 2 = true := by decide +kernel
theorem block0454_5_3 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 3 = true := by decide +kernel
theorem block0454_5_4 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 4 = true := by decide +kernel
theorem block0454_5_5 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 5 = true := by decide +kernel
theorem block0454_4_3 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 4 3 = true := by decide +kernel
theorem block0454_5_8 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 8 = true := by decide +kernel
theorem block0454_5_9 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 9 = true := by decide +kernel
theorem block0454_6_20 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 6 20 = true := by decide +kernel
theorem block0454_6_21 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 6 21 = true := by decide +kernel
theorem block0454_5_11 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 11 = true := by decide +kernel
theorem block0454_7_48 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 7 48 = true := by decide +kernel
theorem block0454_7_49 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 7 49 = true := by decide +kernel
theorem block0454_6_25 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 6 25 = true := by decide +kernel
theorem block0454_5_13 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 13 = true := by decide +kernel
theorem block0454_4_7 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 4 7 = true := by decide +kernel

end Diffraction.Enumeration.Checks
