import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 11, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0621_5_27 : evaluate ⟨5,11,1⟩ ⟨4,6,1⟩ plan0621 5 27 = true := by decide +kernel
theorem block0621_7_112 : evaluate ⟨5,11,1⟩ ⟨4,6,1⟩ plan0621 7 112 = true := by decide +kernel
theorem block0621_7_113 : evaluate ⟨5,11,1⟩ ⟨4,6,1⟩ plan0621 7 113 = true := by decide +kernel
theorem block0621_6_57 : evaluate ⟨5,11,1⟩ ⟨4,6,1⟩ plan0621 6 57 = true := by decide +kernel
theorem block0621_5_29 : evaluate ⟨5,11,1⟩ ⟨4,6,1⟩ plan0621 5 29 = true := by decide +kernel
theorem block0621_8_240 : evaluate ⟨5,11,1⟩ ⟨4,6,1⟩ plan0621 8 240 = true := by decide +kernel
theorem block0621_8_241 : evaluate ⟨5,11,1⟩ ⟨4,6,1⟩ plan0621 8 241 = true := by decide +kernel
theorem block0621_7_121 : evaluate ⟨5,11,1⟩ ⟨4,6,1⟩ plan0621 7 121 = true := by decide +kernel
theorem block0621_6_61 : evaluate ⟨5,11,1⟩ ⟨4,6,1⟩ plan0621 6 61 = true := by decide +kernel
theorem block0621_6_62 : evaluate ⟨5,11,1⟩ ⟨4,6,1⟩ plan0621 6 62 = true := by decide +kernel
theorem block0621_6_63 : evaluate ⟨5,11,1⟩ ⟨4,6,1⟩ plan0621 6 63 = true := by decide +kernel
theorem block0758_0_0 : evaluate ⟨5,11,1⟩ ⟨5,6,1⟩ plan0758 0 0 = true := by decide +kernel
theorem block0776_4_0 : evaluate ⟨5,11,1⟩ ⟨3,7,1⟩ plan0776 4 0 = true := by decide +kernel
theorem block0776_5_2 : evaluate ⟨5,11,1⟩ ⟨3,7,1⟩ plan0776 5 2 = true := by decide +kernel
theorem block0776_5_3 : evaluate ⟨5,11,1⟩ ⟨3,7,1⟩ plan0776 5 3 = true := by decide +kernel
theorem block0776_5_4 : evaluate ⟨5,11,1⟩ ⟨3,7,1⟩ plan0776 5 4 = true := by decide +kernel
theorem block0776_5_5 : evaluate ⟨5,11,1⟩ ⟨3,7,1⟩ plan0776 5 5 = true := by decide +kernel
theorem block0776_4_3 : evaluate ⟨5,11,1⟩ ⟨3,7,1⟩ plan0776 4 3 = true := by decide +kernel
theorem block0776_5_8 : evaluate ⟨5,11,1⟩ ⟨3,7,1⟩ plan0776 5 8 = true := by decide +kernel
theorem block0776_5_9 : evaluate ⟨5,11,1⟩ ⟨3,7,1⟩ plan0776 5 9 = true := by decide +kernel
theorem block0776_6_20 : evaluate ⟨5,11,1⟩ ⟨3,7,1⟩ plan0776 6 20 = true := by decide +kernel
theorem block0776_6_21 : evaluate ⟨5,11,1⟩ ⟨3,7,1⟩ plan0776 6 21 = true := by decide +kernel
theorem block0776_5_11 : evaluate ⟨5,11,1⟩ ⟨3,7,1⟩ plan0776 5 11 = true := by decide +kernel
theorem block0776_6_24 : evaluate ⟨5,11,1⟩ ⟨3,7,1⟩ plan0776 6 24 = true := by decide +kernel
theorem block0776_6_25 : evaluate ⟨5,11,1⟩ ⟨3,7,1⟩ plan0776 6 25 = true := by decide +kernel

end Diffraction.Enumeration.Checks
