import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0456_8_128 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 128 = true := by decide +kernel
theorem block0456_9_258 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 9 258 = true := by decide +kernel
theorem block0456_9_259 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 9 259 = true := by decide +kernel
theorem block0456_8_130 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 130 = true := by decide +kernel
theorem block0456_8_131 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 131 = true := by decide +kernel
theorem block0456_8_132 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 132 = true := by decide +kernel
theorem block0456_8_133 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 133 = true := by decide +kernel
theorem block0456_8_134 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 134 = true := by decide +kernel
theorem block0456_8_135 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 135 = true := by decide +kernel
theorem block0456_8_136 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 136 = true := by decide +kernel
theorem block0456_8_137 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 137 = true := by decide +kernel
theorem block0456_8_138 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 138 = true := by decide +kernel
theorem block0456_8_139 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 139 = true := by decide +kernel
theorem block0456_8_140 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 140 = true := by decide +kernel
theorem block0456_8_141 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 141 = true := by decide +kernel
theorem block0456_8_142 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 142 = true := by decide +kernel
theorem block0456_8_143 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 143 = true := by decide +kernel
theorem block0456_8_144 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 144 = true := by decide +kernel
theorem block0456_8_145 : evaluate ⟨6,4,3⟩ ⟨3,2,2⟩ plan0456 8 145 = true := by decide +kernel

end Diffraction.Enumeration.Checks
