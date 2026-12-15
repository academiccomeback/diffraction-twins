import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0623_6_20 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 20 = true := by decide +kernel
theorem block0623_6_21 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 21 = true := by decide +kernel
theorem block0623_7_44 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 44 = true := by decide +kernel
theorem block0623_7_45 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 45 = true := by decide +kernel
theorem block0623_6_23 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 23 = true := by decide +kernel
theorem block0623_7_48 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 48 = true := by decide +kernel
theorem block0623_7_49 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 49 = true := by decide +kernel
theorem block0623_7_50 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 50 = true := by decide +kernel
theorem block0623_7_51 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 51 = true := by decide +kernel
theorem block0623_7_52 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 52 = true := by decide +kernel
theorem block0623_7_53 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 53 = true := by decide +kernel
theorem block0623_6_27 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 27 = true := by decide +kernel
theorem block0623_6_28 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 28 = true := by decide +kernel
theorem block0623_6_29 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 29 = true := by decide +kernel
theorem block0623_6_30 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 30 = true := by decide +kernel
theorem block0623_6_31 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 31 = true := by decide +kernel
theorem block0623_6_32 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 32 = true := by decide +kernel
theorem block0623_7_66 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 66 = true := by decide +kernel
theorem block0623_7_67 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 67 = true := by decide +kernel
theorem block0623_6_34 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 34 = true := by decide +kernel
theorem block0623_6_35 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 6 35 = true := by decide +kernel
theorem block0623_7_72 : evaluate ⟨6,4,3⟩ ⟨4,3,2⟩ plan0623 7 72 = true := by decide +kernel

end Diffraction.Enumeration.Checks
