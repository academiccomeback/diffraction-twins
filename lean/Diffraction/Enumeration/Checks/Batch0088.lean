import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0626_7_124 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 124 = true := by decide +kernel
theorem block0626_7_125 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 125 = true := by decide +kernel
theorem block0626_7_126 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 126 = true := by decide +kernel
theorem block0626_7_127 : evaluate ⟨6,9,1⟩ ⟨3,5,1⟩ plan0626 7 127 = true := by decide +kernel
theorem block0627_1_0 : evaluate ⟨6,9,1⟩ ⟨4,2,1⟩ plan0627 1 0 = true := by decide +kernel
theorem block0627_1_1 : evaluate ⟨6,9,1⟩ ⟨4,2,1⟩ plan0627 1 1 = true := by decide +kernel
theorem block0628_3_0 : evaluate ⟨6,9,1⟩ ⟨4,3,1⟩ plan0628 3 0 = true := by decide +kernel
theorem block0628_3_1 : evaluate ⟨6,9,1⟩ ⟨4,3,1⟩ plan0628 3 1 = true := by decide +kernel
theorem block0628_3_2 : evaluate ⟨6,9,1⟩ ⟨4,3,1⟩ plan0628 3 2 = true := by decide +kernel
theorem block0628_3_3 : evaluate ⟨6,9,1⟩ ⟨4,3,1⟩ plan0628 3 3 = true := by decide +kernel
theorem block0628_4_8 : evaluate ⟨6,9,1⟩ ⟨4,3,1⟩ plan0628 4 8 = true := by decide +kernel
theorem block0628_4_9 : evaluate ⟨6,9,1⟩ ⟨4,3,1⟩ plan0628 4 9 = true := by decide +kernel
theorem block0628_3_5 : evaluate ⟨6,9,1⟩ ⟨4,3,1⟩ plan0628 3 5 = true := by decide +kernel
theorem block0628_2_3 : evaluate ⟨6,9,1⟩ ⟨4,3,1⟩ plan0628 2 3 = true := by decide +kernel
theorem block0629_6_0 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 0 = true := by decide +kernel
theorem block0629_6_1 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 1 = true := by decide +kernel
theorem block0629_5_1 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 5 1 = true := by decide +kernel
theorem block0629_6_4 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 4 = true := by decide +kernel
theorem block0629_6_5 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 5 = true := by decide +kernel
theorem block0629_5_3 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 5 3 = true := by decide +kernel
theorem block0629_6_8 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 8 = true := by decide +kernel
theorem block0629_6_9 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 9 = true := by decide +kernel

end Diffraction.Enumeration.Checks
