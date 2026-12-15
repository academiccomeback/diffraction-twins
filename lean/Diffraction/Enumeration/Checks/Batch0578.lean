import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (12, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0006_1_0 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 1 0 = true := by decide +kernel
theorem block0006_3_4 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 3 4 = true := by decide +kernel
theorem block0006_12_2560 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 12 2560 = true := by decide +kernel
theorem block0006_12_2561 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 12 2561 = true := by decide +kernel
theorem block0006_11_1281 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 11 1281 = true := by decide +kernel
theorem block0006_10_641 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 10 641 = true := by decide +kernel
theorem block0006_10_642 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 10 642 = true := by decide +kernel
theorem block0006_10_643 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 10 643 = true := by decide +kernel
theorem block0006_10_644 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 10 644 = true := by decide +kernel
theorem block0006_11_1290 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 11 1290 = true := by decide +kernel
theorem block0006_11_1291 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 11 1291 = true := by decide +kernel
theorem block0006_10_646 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 10 646 = true := by decide +kernel
theorem block0006_10_647 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 10 647 = true := by decide +kernel
theorem block0006_9_324 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 9 324 = true := by decide +kernel
theorem block0006_11_1300 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 11 1300 = true := by decide +kernel
theorem block0006_11_1301 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 11 1301 = true := by decide +kernel
theorem block0006_10_651 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 10 651 = true := by decide +kernel
theorem block0006_8_163 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 8 163 = true := by decide +kernel
theorem block0006_8_164 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 8 164 = true := by decide +kernel
theorem block0006_10_660 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 10 660 = true := by decide +kernel
theorem block0006_11_1322 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 11 1322 = true := by decide +kernel
theorem block0006_11_1323 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 11 1323 = true := by decide +kernel
theorem block0006_9_331 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 9 331 = true := by decide +kernel
theorem block0006_7_83 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 7 83 = true := by decide +kernel
theorem block0006_7_84 : evaluate ⟨12,3,2⟩ ⟨4,1,1⟩ plan0006 7 84 = true := by decide +kernel

end Diffraction.Enumeration.Checks
