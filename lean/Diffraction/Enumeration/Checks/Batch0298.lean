import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 5, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0524_3_3 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 3 3 = true := by decide +kernel
theorem block0524_6_32 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 6 32 = true := by decide +kernel
theorem block0524_6_33 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 6 33 = true := by decide +kernel
theorem block0524_5_17 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 5 17 = true := by decide +kernel
theorem block0524_6_36 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 6 36 = true := by decide +kernel
theorem block0524_6_37 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 6 37 = true := by decide +kernel
theorem block0524_5_19 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 5 19 = true := by decide +kernel
theorem block0524_5_20 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 5 20 = true := by decide +kernel
theorem block0524_5_21 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 5 21 = true := by decide +kernel
theorem block0524_4_11 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 4 11 = true := by decide +kernel
theorem block0524_5_24 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 5 24 = true := by decide +kernel
theorem block0524_5_25 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 5 25 = true := by decide +kernel
theorem block0524_4_13 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 4 13 = true := by decide +kernel
theorem block0524_5_28 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 5 28 = true := by decide +kernel
theorem block0524_5_29 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 5 29 = true := by decide +kernel
theorem block0524_5_30 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 5 30 = true := by decide +kernel
theorem block0524_5_31 : evaluate ⟨7,5,2⟩ ⟨5,2,1⟩ plan0524 5 31 = true := by decide +kernel
theorem block0680_2_0 : evaluate ⟨7,5,2⟩ ⟨4,3,2⟩ plan0680 2 0 = true := by decide +kernel
theorem block0680_3_2 : evaluate ⟨7,5,2⟩ ⟨4,3,2⟩ plan0680 3 2 = true := by decide +kernel
theorem block0680_3_3 : evaluate ⟨7,5,2⟩ ⟨4,3,2⟩ plan0680 3 3 = true := by decide +kernel
theorem block0680_3_4 : evaluate ⟨7,5,2⟩ ⟨4,3,2⟩ plan0680 3 4 = true := by decide +kernel
theorem block0680_3_5 : evaluate ⟨7,5,2⟩ ⟨4,3,2⟩ plan0680 3 5 = true := by decide +kernel

end Diffraction.Enumeration.Checks
