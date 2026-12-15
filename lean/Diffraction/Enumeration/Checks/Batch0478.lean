import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0126_8_152 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 8 152 = true := by decide +kernel
theorem block0126_8_153 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 8 153 = true := by decide +kernel
theorem block0126_7_77 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 7 77 = true := by decide +kernel
theorem block0126_6_39 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 6 39 = true := by decide +kernel
theorem block0126_3_5 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 3 5 = true := by decide +kernel
theorem block0126_8_192 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 8 192 = true := by decide +kernel
theorem block0126_8_193 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 8 193 = true := by decide +kernel
theorem block0126_7_97 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 7 97 = true := by decide +kernel
theorem block0126_7_98 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 7 98 = true := by decide +kernel
theorem block0126_7_99 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 7 99 = true := by decide +kernel
theorem block0126_8_200 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 8 200 = true := by decide +kernel
theorem block0126_8_201 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 8 201 = true := by decide +kernel
theorem block0126_7_101 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 7 101 = true := by decide +kernel
theorem block0126_6_51 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 6 51 = true := by decide +kernel
theorem block0126_4_13 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 4 13 = true := by decide +kernel
theorem block0126_3_7 : evaluate ⟨8,3,3⟩ ⟨5,1,1⟩ plan0126 3 7 = true := by decide +kernel
theorem block0257_1_0 : evaluate ⟨8,3,3⟩ ⟨6,2,3⟩ plan0257 1 0 = true := by decide +kernel
theorem block0257_1_1 : evaluate ⟨8,3,3⟩ ⟨6,2,3⟩ plan0257 1 1 = true := by decide +kernel
theorem block0258_1_0 : evaluate ⟨8,3,3⟩ ⟨6,3,2⟩ plan0258 1 0 = true := by decide +kernel
theorem block0258_1_1 : evaluate ⟨8,3,3⟩ ⟨6,3,2⟩ plan0258 1 1 = true := by decide +kernel
theorem block0262_3_0 : evaluate ⟨8,3,3⟩ ⟨4,1,2⟩ plan0262 3 0 = true := by decide +kernel
theorem block0262_3_1 : evaluate ⟨8,3,3⟩ ⟨4,1,2⟩ plan0262 3 1 = true := by decide +kernel
theorem block0262_2_1 : evaluate ⟨8,3,3⟩ ⟨4,1,2⟩ plan0262 2 1 = true := by decide +kernel

end Diffraction.Enumeration.Checks
