import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0933_3_2 : evaluate ⟨8,4,2⟩ ⟨5,3,1⟩ plan0933 3 2 = true := by decide +kernel
theorem block0933_3_3 : evaluate ⟨8,4,2⟩ ⟨5,3,1⟩ plan0933 3 3 = true := by decide +kernel
theorem block0933_4_8 : evaluate ⟨8,4,2⟩ ⟨5,3,1⟩ plan0933 4 8 = true := by decide +kernel
theorem block0933_4_9 : evaluate ⟨8,4,2⟩ ⟨5,3,1⟩ plan0933 4 9 = true := by decide +kernel
theorem block0933_4_10 : evaluate ⟨8,4,2⟩ ⟨5,3,1⟩ plan0933 4 10 = true := by decide +kernel
theorem block0933_4_11 : evaluate ⟨8,4,2⟩ ⟨5,3,1⟩ plan0933 4 11 = true := by decide +kernel
theorem block0933_4_12 : evaluate ⟨8,4,2⟩ ⟨5,3,1⟩ plan0933 4 12 = true := by decide +kernel
theorem block0933_4_13 : evaluate ⟨8,4,2⟩ ⟨5,3,1⟩ plan0933 4 13 = true := by decide +kernel
theorem block0933_4_14 : evaluate ⟨8,4,2⟩ ⟨5,3,1⟩ plan0933 4 14 = true := by decide +kernel
theorem block0933_4_15 : evaluate ⟨8,4,2⟩ ⟨5,3,1⟩ plan0933 4 15 = true := by decide +kernel
theorem block0944_3_0 : evaluate ⟨8,4,2⟩ ⟨6,2,1⟩ plan0944 3 0 = true := by decide +kernel
theorem block0944_3_1 : evaluate ⟨8,4,2⟩ ⟨6,2,1⟩ plan0944 3 1 = true := by decide +kernel
theorem block0944_3_2 : evaluate ⟨8,4,2⟩ ⟨6,2,1⟩ plan0944 3 2 = true := by decide +kernel
theorem block0944_3_3 : evaluate ⟨8,4,2⟩ ⟨6,2,1⟩ plan0944 3 3 = true := by decide +kernel
theorem block0944_4_8 : evaluate ⟨8,4,2⟩ ⟨6,2,1⟩ plan0944 4 8 = true := by decide +kernel
theorem block0944_4_9 : evaluate ⟨8,4,2⟩ ⟨6,2,1⟩ plan0944 4 9 = true := by decide +kernel
theorem block0944_4_10 : evaluate ⟨8,4,2⟩ ⟨6,2,1⟩ plan0944 4 10 = true := by decide +kernel
theorem block0944_4_11 : evaluate ⟨8,4,2⟩ ⟨6,2,1⟩ plan0944 4 11 = true := by decide +kernel
theorem block0944_4_12 : evaluate ⟨8,4,2⟩ ⟨6,2,1⟩ plan0944 4 12 = true := by decide +kernel
theorem block0944_4_13 : evaluate ⟨8,4,2⟩ ⟨6,2,1⟩ plan0944 4 13 = true := by decide +kernel
theorem block0944_4_14 : evaluate ⟨8,4,2⟩ ⟨6,2,1⟩ plan0944 4 14 = true := by decide +kernel
theorem block0944_4_15 : evaluate ⟨8,4,2⟩ ⟨6,2,1⟩ plan0944 4 15 = true := by decide +kernel
theorem block1005_0_0 : evaluate ⟨8,4,2⟩ ⟨7,4,1⟩ plan1005 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
