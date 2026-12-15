import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (18, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0233_3_6 : evaluate ⟨18,2,2⟩ ⟨6,2,1⟩ plan0233 3 6 = true := by decide +kernel
theorem block0233_3_7 : evaluate ⟨18,2,2⟩ ⟨6,2,1⟩ plan0233 3 7 = true := by decide +kernel
theorem block0234_0_0 : evaluate ⟨18,2,2⟩ ⟨15,1,2⟩ plan0234 0 0 = true := by decide +kernel
theorem block0235_0_0 : evaluate ⟨18,2,2⟩ ⟨15,2,1⟩ plan0235 0 0 = true := by decide +kernel
theorem block0238_1_0 : evaluate ⟨18,2,2⟩ ⟨5,1,2⟩ plan0238 1 0 = true := by decide +kernel
theorem block0238_1_1 : evaluate ⟨18,2,2⟩ ⟨5,1,2⟩ plan0238 1 1 = true := by decide +kernel
theorem block0239_1_0 : evaluate ⟨18,2,2⟩ ⟨5,2,1⟩ plan0239 1 0 = true := by decide +kernel
theorem block0239_1_1 : evaluate ⟨18,2,2⟩ ⟨5,2,1⟩ plan0239 1 1 = true := by decide +kernel
theorem block0240_0_0 : evaluate ⟨18,2,2⟩ ⟨16,1,2⟩ plan0240 0 0 = true := by decide +kernel
theorem block0241_0_0 : evaluate ⟨18,2,2⟩ ⟨16,2,1⟩ plan0241 0 0 = true := by decide +kernel
theorem block0246_0_0 : evaluate ⟨18,2,2⟩ ⟨4,1,2⟩ plan0246 0 0 = true := by decide +kernel
theorem block0247_0_0 : evaluate ⟨18,2,2⟩ ⟨4,2,1⟩ plan0247 0 0 = true := by decide +kernel
theorem block0248_0_0 : evaluate ⟨18,2,2⟩ ⟨17,1,2⟩ plan0248 0 0 = true := by decide +kernel
theorem block0249_0_0 : evaluate ⟨18,2,2⟩ ⟨17,2,1⟩ plan0249 0 0 = true := by decide +kernel
theorem block0253_0_0 : evaluate ⟨18,2,2⟩ ⟨3,1,2⟩ plan0253 0 0 = true := by decide +kernel
theorem block0254_0_0 : evaluate ⟨18,2,2⟩ ⟨3,2,1⟩ plan0254 0 0 = true := by decide +kernel
theorem block0255_1_0 : evaluate ⟨18,2,2⟩ ⟨7,2,2⟩ plan0255 1 0 = true := by decide +kernel
theorem block0255_3_4 : evaluate ⟨18,2,2⟩ ⟨7,2,2⟩ plan0255 3 4 = true := by decide +kernel
theorem block0255_3_5 : evaluate ⟨18,2,2⟩ ⟨7,2,2⟩ plan0255 3 5 = true := by decide +kernel
theorem block0255_3_6 : evaluate ⟨18,2,2⟩ ⟨7,2,2⟩ plan0255 3 6 = true := by decide +kernel
theorem block0255_3_7 : evaluate ⟨18,2,2⟩ ⟨7,2,2⟩ plan0255 3 7 = true := by decide +kernel
theorem block0259_1_0 : evaluate ⟨18,2,2⟩ ⟨13,1,1⟩ plan0259 1 0 = true := by decide +kernel
theorem block0259_4_8 : evaluate ⟨18,2,2⟩ ⟨13,1,1⟩ plan0259 4 8 = true := by decide +kernel
theorem block0259_4_9 : evaluate ⟨18,2,2⟩ ⟨13,1,1⟩ plan0259 4 9 = true := by decide +kernel
theorem block0259_4_10 : evaluate ⟨18,2,2⟩ ⟨13,1,1⟩ plan0259 4 10 = true := by decide +kernel
theorem block0259_4_11 : evaluate ⟨18,2,2⟩ ⟨13,1,1⟩ plan0259 4 11 = true := by decide +kernel
theorem block0259_4_12 : evaluate ⟨18,2,2⟩ ⟨13,1,1⟩ plan0259 4 12 = true := by decide +kernel
theorem block0259_4_13 : evaluate ⟨18,2,2⟩ ⟨13,1,1⟩ plan0259 4 13 = true := by decide +kernel
theorem block0259_4_14 : evaluate ⟨18,2,2⟩ ⟨13,1,1⟩ plan0259 4 14 = true := by decide +kernel
theorem block0259_4_15 : evaluate ⟨18,2,2⟩ ⟨13,1,1⟩ plan0259 4 15 = true := by decide +kernel
theorem block0432_1_0 : evaluate ⟨18,2,2⟩ ⟨6,2,2⟩ plan0432 1 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
