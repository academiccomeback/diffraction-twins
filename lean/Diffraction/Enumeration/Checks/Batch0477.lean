import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0114_5_25 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 5 25 = true := by decide +kernel
theorem block0114_4_13 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 4 13 = true := by decide +kernel
theorem block0114_3_7 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 3 7 = true := by decide +kernel
theorem block0115_3_0 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 3 0 = true := by decide +kernel
theorem block0115_4_2 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 4 2 = true := by decide +kernel
theorem block0115_5_6 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 5 6 = true := by decide +kernel
theorem block0115_5_7 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 5 7 = true := by decide +kernel
theorem block0115_3_2 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 3 2 = true := by decide +kernel
theorem block0115_5_12 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 5 12 = true := by decide +kernel
theorem block0115_5_13 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 5 13 = true := by decide +kernel
theorem block0115_4_7 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 4 7 = true := by decide +kernel
theorem block0115_4_8 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 4 8 = true := by decide +kernel
theorem block0115_5_18 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 5 18 = true := by decide +kernel
theorem block0115_5_19 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 5 19 = true := by decide +kernel
theorem block0115_3_5 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 3 5 = true := by decide +kernel
theorem block0115_6_48 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 6 48 = true := by decide +kernel
theorem block0115_6_49 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 6 49 = true := by decide +kernel
theorem block0115_5_25 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 5 25 = true := by decide +kernel
theorem block0115_4_13 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 4 13 = true := by decide +kernel
theorem block0115_3_7 : evaluate ⟨8,3,3⟩ ⟨3,2,1⟩ plan0115 3 7 = true := by decide +kernel
theorem block0125_0_0 : evaluate ⟨8,3,3⟩ ⟨5,3,3⟩ plan0125 0 0 = true := by decide +kernel
theorem block0126_1_0 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 1 0 = true := by decide +kernel
theorem block0126_4_8 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 4 8 = true := by decide +kernel
theorem block0126_8_144 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 8 144 = true := by decide +kernel
theorem block0126_8_145 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 8 145 = true := by decide +kernel
theorem block0126_7_73 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 7 73 = true := by decide +kernel
theorem block0126_7_74 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 7 74 = true := by decide +kernel
theorem block0126_7_75 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 7 75 = true := by decide +kernel

end Diffraction.Enumeration.Checks
