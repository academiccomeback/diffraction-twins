import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0470_3_2 : evaluate ⟨9,6,1⟩ ⟨6,4,1⟩ plan0470 3 2 = true := by decide +kernel
theorem block0470_4_6 : evaluate ⟨9,6,1⟩ ⟨6,4,1⟩ plan0470 4 6 = true := by decide +kernel
theorem block0470_4_7 : evaluate ⟨9,6,1⟩ ⟨6,4,1⟩ plan0470 4 7 = true := by decide +kernel
theorem block0470_4_8 : evaluate ⟨9,6,1⟩ ⟨6,4,1⟩ plan0470 4 8 = true := by decide +kernel
theorem block0470_4_9 : evaluate ⟨9,6,1⟩ ⟨6,4,1⟩ plan0470 4 9 = true := by decide +kernel
theorem block0470_4_10 : evaluate ⟨9,6,1⟩ ⟨6,4,1⟩ plan0470 4 10 = true := by decide +kernel
theorem block0470_4_11 : evaluate ⟨9,6,1⟩ ⟨6,4,1⟩ plan0470 4 11 = true := by decide +kernel
theorem block0470_4_12 : evaluate ⟨9,6,1⟩ ⟨6,4,1⟩ plan0470 4 12 = true := by decide +kernel
theorem block0470_4_13 : evaluate ⟨9,6,1⟩ ⟨6,4,1⟩ plan0470 4 13 = true := by decide +kernel
theorem block0470_4_14 : evaluate ⟨9,6,1⟩ ⟨6,4,1⟩ plan0470 4 14 = true := by decide +kernel
theorem block0470_5_30 : evaluate ⟨9,6,1⟩ ⟨6,4,1⟩ plan0470 5 30 = true := by decide +kernel
theorem block0470_5_31 : evaluate ⟨9,6,1⟩ ⟨6,4,1⟩ plan0470 5 31 = true := by decide +kernel
theorem block0577_3_0 : evaluate ⟨9,6,1⟩ ⟨5,4,1⟩ plan0577 3 0 = true := by decide +kernel
theorem block0577_3_1 : evaluate ⟨9,6,1⟩ ⟨5,4,1⟩ plan0577 3 1 = true := by decide +kernel
theorem block0577_3_2 : evaluate ⟨9,6,1⟩ ⟨5,4,1⟩ plan0577 3 2 = true := by decide +kernel
theorem block0577_4_6 : evaluate ⟨9,6,1⟩ ⟨5,4,1⟩ plan0577 4 6 = true := by decide +kernel
theorem block0577_4_7 : evaluate ⟨9,6,1⟩ ⟨5,4,1⟩ plan0577 4 7 = true := by decide +kernel
theorem block0577_4_8 : evaluate ⟨9,6,1⟩ ⟨5,4,1⟩ plan0577 4 8 = true := by decide +kernel
theorem block0577_4_9 : evaluate ⟨9,6,1⟩ ⟨5,4,1⟩ plan0577 4 9 = true := by decide +kernel
theorem block0577_3_5 : evaluate ⟨9,6,1⟩ ⟨5,4,1⟩ plan0577 3 5 = true := by decide +kernel
theorem block0577_4_12 : evaluate ⟨9,6,1⟩ ⟨5,4,1⟩ plan0577 4 12 = true := by decide +kernel
theorem block0577_4_13 : evaluate ⟨9,6,1⟩ ⟨5,4,1⟩ plan0577 4 13 = true := by decide +kernel

end Diffraction.Enumeration.Checks
