import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0622_8_125 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 125 = true := by decide +kernel
theorem block0622_9_252 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 252 = true := by decide +kernel
theorem block0622_9_253 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 253 = true := by decide +kernel
theorem block0622_8_127 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 127 = true := by decide +kernel
theorem block0622_8_128 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 128 = true := by decide +kernel
theorem block0622_9_258 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 258 = true := by decide +kernel
theorem block0622_9_259 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 259 = true := by decide +kernel
theorem block0622_9_260 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 260 = true := by decide +kernel
theorem block0622_9_261 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 261 = true := by decide +kernel
theorem block0622_9_262 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 262 = true := by decide +kernel
theorem block0622_9_263 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 263 = true := by decide +kernel
theorem block0622_8_132 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 132 = true := by decide +kernel
theorem block0622_9_266 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 266 = true := by decide +kernel
theorem block0622_9_267 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 267 = true := by decide +kernel
theorem block0622_9_268 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 268 = true := by decide +kernel
theorem block0622_9_269 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 269 = true := by decide +kernel
theorem block0622_9_270 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 270 = true := by decide +kernel
theorem block0622_9_271 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 271 = true := by decide +kernel
theorem block0622_8_136 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 8 136 = true := by decide +kernel
theorem block0622_9_274 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 274 = true := by decide +kernel
theorem block0622_9_275 : evaluate ⟨6,4,3⟩ ⟨4,2,2⟩ plan0622 9 275 = true := by decide +kernel

end Diffraction.Enumeration.Checks
