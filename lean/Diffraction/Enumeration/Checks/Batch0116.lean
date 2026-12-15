import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 11, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0271_0_0 : evaluate ⟨5,11,1⟩ ⟨5,8,1⟩ plan0271 0 0 = true := by decide +kernel
theorem block0298_2_0 : evaluate ⟨5,11,1⟩ ⟨3,2,1⟩ plan0298 2 0 = true := by decide +kernel
theorem block0298_2_1 : evaluate ⟨5,11,1⟩ ⟨3,2,1⟩ plan0298 2 1 = true := by decide +kernel
theorem block0298_1_1 : evaluate ⟨5,11,1⟩ ⟨3,2,1⟩ plan0298 1 1 = true := by decide +kernel
theorem block0299_1_0 : evaluate ⟨5,11,1⟩ ⟨4,10,1⟩ plan0299 1 0 = true := by decide +kernel
theorem block0299_2_2 : evaluate ⟨5,11,1⟩ ⟨4,10,1⟩ plan0299 2 2 = true := by decide +kernel
theorem block0299_3_6 : evaluate ⟨5,11,1⟩ ⟨4,10,1⟩ plan0299 3 6 = true := by decide +kernel
theorem block0299_3_7 : evaluate ⟨5,11,1⟩ ⟨4,10,1⟩ plan0299 3 7 = true := by decide +kernel
theorem block0408_2_0 : evaluate ⟨5,11,1⟩ ⟨3,3,1⟩ plan0408 2 0 = true := by decide +kernel
theorem block0408_3_2 : evaluate ⟨5,11,1⟩ ⟨3,3,1⟩ plan0408 3 2 = true := by decide +kernel
theorem block0408_3_3 : evaluate ⟨5,11,1⟩ ⟨3,3,1⟩ plan0408 3 3 = true := by decide +kernel
theorem block0408_3_4 : evaluate ⟨5,11,1⟩ ⟨3,3,1⟩ plan0408 3 4 = true := by decide +kernel
theorem block0408_3_5 : evaluate ⟨5,11,1⟩ ⟨3,3,1⟩ plan0408 3 5 = true := by decide +kernel
theorem block0408_2_3 : evaluate ⟨5,11,1⟩ ⟨3,3,1⟩ plan0408 2 3 = true := by decide +kernel
theorem block0409_2_0 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 2 0 = true := by decide +kernel
theorem block0409_4_4 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 4 4 = true := by decide +kernel
theorem block0409_5_10 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 5 10 = true := by decide +kernel
theorem block0409_5_11 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 5 11 = true := by decide +kernel
theorem block0409_6_24 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 6 24 = true := by decide +kernel
theorem block0409_6_25 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 6 25 = true := by decide +kernel
theorem block0409_5_13 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 5 13 = true := by decide +kernel
theorem block0409_4_7 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 4 7 = true := by decide +kernel
theorem block0409_4_8 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 4 8 = true := by decide +kernel
theorem block0409_5_18 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 5 18 = true := by decide +kernel
theorem block0409_5_19 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 5 19 = true := by decide +kernel
theorem block0409_5_20 : evaluate ⟨5,11,1⟩ ⟨4,9,1⟩ plan0409 5 20 = true := by decide +kernel

end Diffraction.Enumeration.Checks
