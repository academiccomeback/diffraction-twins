import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0623_7_104 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 104 = true := by decide +kernel
theorem block0623_7_105 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 105 = true := by decide +kernel
theorem block0623_6_53 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 53 = true := by decide +kernel
theorem block0623_7_108 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 108 = true := by decide +kernel
theorem block0623_7_109 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 109 = true := by decide +kernel
theorem block0623_6_55 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 55 = true := by decide +kernel
theorem block0623_7_112 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 112 = true := by decide +kernel
theorem block0623_7_113 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 113 = true := by decide +kernel
theorem block0623_7_114 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 114 = true := by decide +kernel
theorem block0623_7_115 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 115 = true := by decide +kernel
theorem block0623_7_116 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 116 = true := by decide +kernel
theorem block0623_7_117 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 117 = true := by decide +kernel
theorem block0623_6_59 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 59 = true := by decide +kernel
theorem block0623_6_60 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 60 = true := by decide +kernel
theorem block0623_6_61 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 61 = true := by decide +kernel
theorem block0623_6_62 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 62 = true := by decide +kernel
theorem block0623_7_126 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 126 = true := by decide +kernel
theorem block0623_7_127 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 127 = true := by decide +kernel
theorem block0738_1_0 : evaluate ⟨6,4,3⟩ ⟨5,2,3⟩ plan0738 1 0 = true := by decide +kernel
theorem block0738_2_2 : evaluate ⟨6,4,3⟩ ⟨5,2,3⟩ plan0738 2 2 = true := by decide +kernel
theorem block0738_2_3 : evaluate ⟨6,4,3⟩ ⟨5,2,3⟩ plan0738 2 3 = true := by decide +kernel
theorem block0749_1_0 : evaluate ⟨6,4,3⟩ ⟨3,3,1⟩ plan0749 1 0 = true := by decide +kernel
theorem block0749_1_1 : evaluate ⟨6,4,3⟩ ⟨3,3,1⟩ plan0749 1 1 = true := by decide +kernel

end Diffraction.Enumeration.Checks
