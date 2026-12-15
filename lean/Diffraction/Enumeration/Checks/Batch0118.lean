import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 11, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0454_5_16 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 16 = true := by decide +kernel
theorem block0454_5_17 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 17 = true := by decide +kernel
theorem block0454_7_72 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 7 72 = true := by decide +kernel
theorem block0454_7_73 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 7 73 = true := by decide +kernel
theorem block0454_6_37 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 6 37 = true := by decide +kernel
theorem block0454_5_19 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 19 = true := by decide +kernel
theorem block0454_6_40 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 6 40 = true := by decide +kernel
theorem block0454_6_41 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 6 41 = true := by decide +kernel
theorem block0454_5_21 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 5 21 = true := by decide +kernel
theorem block0454_4_11 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 4 11 = true := by decide +kernel
theorem block0454_3_6 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 3 6 = true := by decide +kernel
theorem block0454_4_14 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 4 14 = true := by decide +kernel
theorem block0454_4_15 : evaluate ⟨5,11,1⟩ ⟨3,4,1⟩ plan0454 4 15 = true := by decide +kernel
theorem block0455_2_0 : evaluate ⟨5,11,1⟩ ⟨4,8,1⟩ plan0455 2 0 = true := by decide +kernel
theorem block0455_4_4 : evaluate ⟨5,11,1⟩ ⟨4,8,1⟩ plan0455 4 4 = true := by decide +kernel
theorem block0455_7_40 : evaluate ⟨5,11,1⟩ ⟨4,8,1⟩ plan0455 7 40 = true := by decide +kernel
theorem block0455_7_41 : evaluate ⟨5,11,1⟩ ⟨4,8,1⟩ plan0455 7 41 = true := by decide +kernel
theorem block0455_6_21 : evaluate ⟨5,11,1⟩ ⟨4,8,1⟩ plan0455 6 21 = true := by decide +kernel
theorem block0455_5_11 : evaluate ⟨5,11,1⟩ ⟨4,8,1⟩ plan0455 5 11 = true := by decide +kernel
theorem block0455_7_48 : evaluate ⟨5,11,1⟩ ⟨4,8,1⟩ plan0455 7 48 = true := by decide +kernel
theorem block0455_7_49 : evaluate ⟨5,11,1⟩ ⟨4,8,1⟩ plan0455 7 49 = true := by decide +kernel
theorem block0455_6_25 : evaluate ⟨5,11,1⟩ ⟨4,8,1⟩ plan0455 6 25 = true := by decide +kernel

end Diffraction.Enumeration.Checks
