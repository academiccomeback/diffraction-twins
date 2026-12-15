import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 6, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0429_7_106 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 7 106 = true := by decide +kernel
theorem block0429_7_107 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 7 107 = true := by decide +kernel
theorem block0429_7_108 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 7 108 = true := by decide +kernel
theorem block0429_7_109 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 7 109 = true := by decide +kernel
theorem block0429_6_55 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 6 55 = true := by decide +kernel
theorem block0429_6_56 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 6 56 = true := by decide +kernel
theorem block0429_7_114 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 7 114 = true := by decide +kernel
theorem block0429_7_115 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 7 115 = true := by decide +kernel
theorem block0429_7_116 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 7 116 = true := by decide +kernel
theorem block0429_7_117 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 7 117 = true := by decide +kernel
theorem block0429_6_59 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 6 59 = true := by decide +kernel
theorem block0429_6_60 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 6 60 = true := by decide +kernel
theorem block0429_7_122 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 7 122 = true := by decide +kernel
theorem block0429_7_123 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 7 123 = true := by decide +kernel
theorem block0429_7_124 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 7 124 = true := by decide +kernel
theorem block0429_7_125 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 7 125 = true := by decide +kernel
theorem block0429_6_63 : evaluate ⟨6,6,2⟩ ⟨4,3,1⟩ plan0429 6 63 = true := by decide +kernel
theorem block0504_1_0 : evaluate ⟨6,6,2⟩ ⟨5,3,2⟩ plan0504 1 0 = true := by decide +kernel
theorem block0504_2_2 : evaluate ⟨6,6,2⟩ ⟨5,3,2⟩ plan0504 2 2 = true := by decide +kernel
theorem block0504_2_3 : evaluate ⟨6,6,2⟩ ⟨5,3,2⟩ plan0504 2 3 = true := by decide +kernel
theorem block0523_5_0 : evaluate ⟨6,6,2⟩ ⟨3,4,1⟩ plan0523 5 0 = true := by decide +kernel
theorem block0523_5_1 : evaluate ⟨6,6,2⟩ ⟨3,4,1⟩ plan0523 5 1 = true := by decide +kernel

end Diffraction.Enumeration.Checks
