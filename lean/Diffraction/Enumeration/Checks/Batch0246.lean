import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 7, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0905_3_5 : evaluate ⟨5,7,2⟩ ⟨3,4,2⟩ plan0905 3 5 = true := by decide +kernel
theorem block0905_3_6 : evaluate ⟨5,7,2⟩ ⟨3,4,2⟩ plan0905 3 6 = true := by decide +kernel
theorem block0905_3_7 : evaluate ⟨5,7,2⟩ ⟨3,4,2⟩ plan0905 3 7 = true := by decide +kernel
theorem block0915_1_0 : evaluate ⟨5,7,2⟩ ⟨4,3,2⟩ plan0915 1 0 = true := by decide +kernel
theorem block0915_1_1 : evaluate ⟨5,7,2⟩ ⟨4,3,2⟩ plan0915 1 1 = true := by decide +kernel
theorem block0929_4_0 : evaluate ⟨5,7,2⟩ ⟨4,4,1⟩ plan0929 4 0 = true := by decide +kernel
theorem block0929_4_1 : evaluate ⟨5,7,2⟩ ⟨4,4,1⟩ plan0929 4 1 = true := by decide +kernel
theorem block0929_4_2 : evaluate ⟨5,7,2⟩ ⟨4,4,1⟩ plan0929 4 2 = true := by decide +kernel
theorem block0929_4_3 : evaluate ⟨5,7,2⟩ ⟨4,4,1⟩ plan0929 4 3 = true := by decide +kernel
theorem block0929_4_4 : evaluate ⟨5,7,2⟩ ⟨4,4,1⟩ plan0929 4 4 = true := by decide +kernel
theorem block0929_4_5 : evaluate ⟨5,7,2⟩ ⟨4,4,1⟩ plan0929 4 5 = true := by decide +kernel
theorem block0929_4_6 : evaluate ⟨5,7,2⟩ ⟨4,4,1⟩ plan0929 4 6 = true := by decide +kernel
theorem block0929_4_7 : evaluate ⟨5,7,2⟩ ⟨4,4,1⟩ plan0929 4 7 = true := by decide +kernel
theorem block0929_3_4 : evaluate ⟨5,7,2⟩ ⟨4,4,1⟩ plan0929 3 4 = true := by decide +kernel
theorem block0929_3_5 : evaluate ⟨5,7,2⟩ ⟨4,4,1⟩ plan0929 3 5 = true := by decide +kernel
theorem block0929_3_6 : evaluate ⟨5,7,2⟩ ⟨4,4,1⟩ plan0929 3 6 = true := by decide +kernel
theorem block0929_3_7 : evaluate ⟨5,7,2⟩ ⟨4,4,1⟩ plan0929 3 7 = true := by decide +kernel
theorem block0942_3_0 : evaluate ⟨5,7,2⟩ ⟨3,5,1⟩ plan0942 3 0 = true := by decide +kernel
theorem block0942_3_1 : evaluate ⟨5,7,2⟩ ⟨3,5,1⟩ plan0942 3 1 = true := by decide +kernel
theorem block0942_3_2 : evaluate ⟨5,7,2⟩ ⟨3,5,1⟩ plan0942 3 2 = true := by decide +kernel
theorem block0942_3_3 : evaluate ⟨5,7,2⟩ ⟨3,5,1⟩ plan0942 3 3 = true := by decide +kernel
theorem block0942_3_4 : evaluate ⟨5,7,2⟩ ⟨3,5,1⟩ plan0942 3 4 = true := by decide +kernel

end Diffraction.Enumeration.Checks
