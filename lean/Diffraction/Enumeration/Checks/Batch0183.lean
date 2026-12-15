import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (10, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0051_1_0 : evaluate ⟨10,3,2⟩ ⟨4,1,1⟩ plan0051 1 0 = true := by decide +kernel
theorem block0051_3_4 : evaluate ⟨10,3,2⟩ ⟨4,1,1⟩ plan0051 3 4 = true := by decide +kernel
theorem block0051_4_10 : evaluate ⟨10,3,2⟩ ⟨4,1,1⟩ plan0051 4 10 = true := by decide +kernel
theorem block0051_4_11 : evaluate ⟨10,3,2⟩ ⟨4,1,1⟩ plan0051 4 11 = true := by decide +kernel
theorem block0051_4_12 : evaluate ⟨10,3,2⟩ ⟨4,1,1⟩ plan0051 4 12 = true := by decide +kernel
theorem block0051_4_13 : evaluate ⟨10,3,2⟩ ⟨4,1,1⟩ plan0051 4 13 = true := by decide +kernel
theorem block0051_3_7 : evaluate ⟨10,3,2⟩ ⟨4,1,1⟩ plan0051 3 7 = true := by decide +kernel
theorem block0122_0_0 : evaluate ⟨10,3,2⟩ ⟨7,3,2⟩ plan0122 0 0 = true := by decide +kernel
theorem block0124_0_0 : evaluate ⟨10,3,2⟩ ⟨5,1,1⟩ plan0124 0 0 = true := by decide +kernel
theorem block0236_0_0 : evaluate ⟨10,3,2⟩ ⟨9,2,2⟩ plan0236 0 0 = true := by decide +kernel
theorem block0252_0_0 : evaluate ⟨10,3,2⟩ ⟨3,2,1⟩ plan0252 0 0 = true := by decide +kernel
theorem block0291_0_0 : evaluate ⟨10,3,2⟩ ⟨6,3,2⟩ plan0291 0 0 = true := by decide +kernel
theorem block0296_0_0 : evaluate ⟨10,3,2⟩ ⟨6,1,1⟩ plan0296 0 0 = true := by decide +kernel
theorem block0353_0_0 : evaluate ⟨10,3,2⟩ ⟨8,2,2⟩ plan0353 0 0 = true := by decide +kernel
theorem block0365_0_0 : evaluate ⟨10,3,2⟩ ⟨4,2,1⟩ plan0365 0 0 = true := by decide +kernel
theorem block0511_0_0 : evaluate ⟨10,3,2⟩ ⟨7,2,2⟩ plan0511 0 0 = true := by decide +kernel
theorem block0527_1_0 : evaluate ⟨10,3,2⟩ ⟨5,2,1⟩ plan0527 1 0 = true := by decide +kernel
theorem block0527_2_2 : evaluate ⟨10,3,2⟩ ⟨5,2,1⟩ plan0527 2 2 = true := by decide +kernel
theorem block0527_2_3 : evaluate ⟨10,3,2⟩ ⟨5,2,1⟩ plan0527 2 3 = true := by decide +kernel
theorem block0689_0_0 : evaluate ⟨10,3,2⟩ ⟨6,2,2⟩ plan0689 0 0 = true := by decide +kernel
theorem block0707_1_0 : evaluate ⟨10,3,2⟩ ⟨6,2,1⟩ plan0707 1 0 = true := by decide +kernel
theorem block0707_3_4 : evaluate ⟨10,3,2⟩ ⟨6,2,1⟩ plan0707 3 4 = true := by decide +kernel
theorem block0707_3_5 : evaluate ⟨10,3,2⟩ ⟨6,2,1⟩ plan0707 3 5 = true := by decide +kernel
theorem block0707_3_6 : evaluate ⟨10,3,2⟩ ⟨6,2,1⟩ plan0707 3 6 = true := by decide +kernel
theorem block0707_3_7 : evaluate ⟨10,3,2⟩ ⟨6,2,1⟩ plan0707 3 7 = true := by decide +kernel
theorem block0764_0_0 : evaluate ⟨10,3,2⟩ ⟨5,3,2⟩ plan0764 0 0 = true := by decide +kernel
theorem block0769_0_0 : evaluate ⟨10,3,2⟩ ⟨7,1,1⟩ plan0769 0 0 = true := by decide +kernel
theorem block0921_0_0 : evaluate ⟨10,3,2⟩ ⟨5,2,2⟩ plan0921 0 0 = true := by decide +kernel
theorem block0935_1_0 : evaluate ⟨10,3,2⟩ ⟨7,2,1⟩ plan0935 1 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
