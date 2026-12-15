import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0783_0_0 : evaluate ⟨8,6,1⟩ ⟨6,4,1⟩ plan0783 0 0 = true := by decide +kernel
theorem block0871_3_0 : evaluate ⟨8,6,1⟩ ⟨5,2,1⟩ plan0871 3 0 = true := by decide +kernel
theorem block0871_3_1 : evaluate ⟨8,6,1⟩ ⟨5,2,1⟩ plan0871 3 1 = true := by decide +kernel
theorem block0871_3_2 : evaluate ⟨8,6,1⟩ ⟨5,2,1⟩ plan0871 3 2 = true := by decide +kernel
theorem block0871_4_6 : evaluate ⟨8,6,1⟩ ⟨5,2,1⟩ plan0871 4 6 = true := by decide +kernel
theorem block0871_4_7 : evaluate ⟨8,6,1⟩ ⟨5,2,1⟩ plan0871 4 7 = true := by decide +kernel
theorem block0871_3_4 : evaluate ⟨8,6,1⟩ ⟨5,2,1⟩ plan0871 3 4 = true := by decide +kernel
theorem block0871_4_10 : evaluate ⟨8,6,1⟩ ⟨5,2,1⟩ plan0871 4 10 = true := by decide +kernel
theorem block0871_4_11 : evaluate ⟨8,6,1⟩ ⟨5,2,1⟩ plan0871 4 11 = true := by decide +kernel
theorem block0871_4_12 : evaluate ⟨8,6,1⟩ ⟨5,2,1⟩ plan0871 4 12 = true := by decide +kernel
theorem block0871_4_13 : evaluate ⟨8,6,1⟩ ⟨5,2,1⟩ plan0871 4 13 = true := by decide +kernel
theorem block0871_4_14 : evaluate ⟨8,6,1⟩ ⟨5,2,1⟩ plan0871 4 14 = true := by decide +kernel
theorem block0871_4_15 : evaluate ⟨8,6,1⟩ ⟨5,2,1⟩ plan0871 4 15 = true := by decide +kernel
theorem block0872_2_0 : evaluate ⟨8,6,1⟩ ⟨5,3,1⟩ plan0872 2 0 = true := by decide +kernel
theorem block0872_3_2 : evaluate ⟨8,6,1⟩ ⟨5,3,1⟩ plan0872 3 2 = true := by decide +kernel
theorem block0872_3_3 : evaluate ⟨8,6,1⟩ ⟨5,3,1⟩ plan0872 3 3 = true := by decide +kernel
theorem block0872_3_4 : evaluate ⟨8,6,1⟩ ⟨5,3,1⟩ plan0872 3 4 = true := by decide +kernel
theorem block0872_3_5 : evaluate ⟨8,6,1⟩ ⟨5,3,1⟩ plan0872 3 5 = true := by decide +kernel
theorem block0872_3_6 : evaluate ⟨8,6,1⟩ ⟨5,3,1⟩ plan0872 3 6 = true := by decide +kernel
theorem block0872_4_14 : evaluate ⟨8,6,1⟩ ⟨5,3,1⟩ plan0872 4 14 = true := by decide +kernel
theorem block0872_4_15 : evaluate ⟨8,6,1⟩ ⟨5,3,1⟩ plan0872 4 15 = true := by decide +kernel
theorem block0873_2_0 : evaluate ⟨8,6,1⟩ ⟨5,4,1⟩ plan0873 2 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
