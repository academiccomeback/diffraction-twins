import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0577_4_14 : evaluate ⟨9,6,1⟩ ⟨5,4,1⟩ plan0577 4 14 = true := by decide +kernel
theorem block0577_5_30 : evaluate ⟨9,6,1⟩ ⟨5,4,1⟩ plan0577 5 30 = true := by decide +kernel
theorem block0577_5_31 : evaluate ⟨9,6,1⟩ ⟨5,4,1⟩ plan0577 5 31 = true := by decide +kernel
theorem block0578_3_0 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 3 0 = true := by decide +kernel
theorem block0578_4_2 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 4 2 = true := by decide +kernel
theorem block0578_4_3 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 4 3 = true := by decide +kernel
theorem block0578_4_4 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 4 4 = true := by decide +kernel
theorem block0578_5_10 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 5 10 = true := by decide +kernel
theorem block0578_5_11 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 5 11 = true := by decide +kernel
theorem block0578_5_12 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 5 12 = true := by decide +kernel
theorem block0578_5_13 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 5 13 = true := by decide +kernel
theorem block0578_5_14 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 5 14 = true := by decide +kernel
theorem block0578_6_30 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 6 30 = true := by decide +kernel
theorem block0578_6_31 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 6 31 = true := by decide +kernel
theorem block0578_4_8 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 4 8 = true := by decide +kernel
theorem block0578_5_18 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 5 18 = true := by decide +kernel
theorem block0578_5_19 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 5 19 = true := by decide +kernel
theorem block0578_4_10 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 4 10 = true := by decide +kernel
theorem block0578_5_22 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 5 22 = true := by decide +kernel
theorem block0578_6_46 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 6 46 = true := by decide +kernel
theorem block0578_6_47 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 6 47 = true := by decide +kernel
theorem block0578_5_24 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 5 24 = true := by decide +kernel
theorem block0578_5_25 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 5 25 = true := by decide +kernel

end Diffraction.Enumeration.Checks
