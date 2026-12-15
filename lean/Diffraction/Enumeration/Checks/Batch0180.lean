import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 5, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0251_4_10 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 4 10 = true := by decide +kernel
theorem block0251_7_88 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 88 = true := by decide +kernel
theorem block0251_7_89 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 89 = true := by decide +kernel
theorem block0251_6_45 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 45 = true := by decide +kernel
theorem block0251_6_46 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 46 = true := by decide +kernel
theorem block0251_6_47 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 47 = true := by decide +kernel
theorem block0251_8_192 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 8 192 = true := by decide +kernel
theorem block0251_8_193 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 8 193 = true := by decide +kernel
theorem block0251_7_97 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 97 = true := by decide +kernel
theorem block0251_7_98 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 98 = true := by decide +kernel
theorem block0251_7_99 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 99 = true := by decide +kernel
theorem block0251_7_100 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 100 = true := by decide +kernel
theorem block0251_7_101 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 101 = true := by decide +kernel
theorem block0251_6_51 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 51 = true := by decide +kernel
theorem block0251_4_13 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 4 13 = true := by decide +kernel
theorem block0251_7_112 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 112 = true := by decide +kernel
theorem block0251_7_113 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 7 113 = true := by decide +kernel
theorem block0251_6_57 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 57 = true := by decide +kernel
theorem block0251_6_58 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 58 = true := by decide +kernel
theorem block0251_6_59 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 6 59 = true := by decide +kernel
theorem block0251_4_15 : evaluate ⟨6,5,2⟩ ⟨3,2,1⟩ plan0251 4 15 = true := by decide +kernel
theorem block0453_0_0 : evaluate ⟨6,5,2⟩ ⟨4,1,1⟩ plan0453 0 0 = true := by decide +kernel
theorem block0688_0_0 : evaluate ⟨6,5,2⟩ ⟨4,4,2⟩ plan0688 0 0 = true := by decide +kernel
theorem block0695_0_0 : evaluate ⟨6,5,2⟩ ⟨5,3,2⟩ plan0695 0 0 = true := by decide +kernel
theorem block0723_2_0 : evaluate ⟨6,5,2⟩ ⟨3,3,1⟩ plan0723 2 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
