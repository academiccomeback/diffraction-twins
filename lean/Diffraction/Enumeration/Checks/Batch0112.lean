import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0578_5_26 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 5 26 = true := by decide +kernel
theorem block0578_6_54 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 6 54 = true := by decide +kernel
theorem block0578_6_55 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 6 55 = true := by decide +kernel
theorem block0578_5_28 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 5 28 = true := by decide +kernel
theorem block0578_6_58 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 6 58 = true := by decide +kernel
theorem block0578_6_59 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 6 59 = true := by decide +kernel
theorem block0578_5_30 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 5 30 = true := by decide +kernel
theorem block0578_6_62 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 6 62 = true := by decide +kernel
theorem block0578_6_63 : evaluate ⟨9,6,1⟩ ⟨6,3,1⟩ plan0578 6 63 = true := by decide +kernel
theorem block0641_3_0 : evaluate ⟨9,6,1⟩ ⟨4,4,1⟩ plan0641 3 0 = true := by decide +kernel
theorem block0641_3_1 : evaluate ⟨9,6,1⟩ ⟨4,4,1⟩ plan0641 3 1 = true := by decide +kernel
theorem block0641_3_2 : evaluate ⟨9,6,1⟩ ⟨4,4,1⟩ plan0641 3 2 = true := by decide +kernel
theorem block0641_3_3 : evaluate ⟨9,6,1⟩ ⟨4,4,1⟩ plan0641 3 3 = true := by decide +kernel
theorem block0641_3_4 : evaluate ⟨9,6,1⟩ ⟨4,4,1⟩ plan0641 3 4 = true := by decide +kernel
theorem block0641_3_5 : evaluate ⟨9,6,1⟩ ⟨4,4,1⟩ plan0641 3 5 = true := by decide +kernel
theorem block0641_3_6 : evaluate ⟨9,6,1⟩ ⟨4,4,1⟩ plan0641 3 6 = true := by decide +kernel
theorem block0641_4_14 : evaluate ⟨9,6,1⟩ ⟨4,4,1⟩ plan0641 4 14 = true := by decide +kernel
theorem block0641_4_15 : evaluate ⟨9,6,1⟩ ⟨4,4,1⟩ plan0641 4 15 = true := by decide +kernel
theorem block0642_2_0 : evaluate ⟨9,6,1⟩ ⟨5,5,1⟩ plan0642 2 0 = true := by decide +kernel
theorem block0642_2_1 : evaluate ⟨9,6,1⟩ ⟨5,5,1⟩ plan0642 2 1 = true := by decide +kernel
theorem block0642_2_2 : evaluate ⟨9,6,1⟩ ⟨5,5,1⟩ plan0642 2 2 = true := by decide +kernel
theorem block0642_3_6 : evaluate ⟨9,6,1⟩ ⟨5,5,1⟩ plan0642 3 6 = true := by decide +kernel
theorem block0642_3_7 : evaluate ⟨9,6,1⟩ ⟨5,5,1⟩ plan0642 3 7 = true := by decide +kernel
theorem block0643_3_0 : evaluate ⟨9,6,1⟩ ⟨6,2,1⟩ plan0643 3 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
