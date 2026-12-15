import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (16, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0594_2_3 : evaluate ⟨16,2,2⟩ ⟨12,1,1⟩ plan0594 2 3 = true := by decide +kernel
theorem block0967_0_0 : evaluate ⟨16,2,2⟩ ⟨5,2,2⟩ plan0967 0 0 = true := by decide +kernel
theorem block0979_0_0 : evaluate ⟨16,2,2⟩ ⟨13,1,1⟩ plan0979 0 0 = true := by decide +kernel
theorem block1303_0_0 : evaluate ⟨16,2,2⟩ ⟨4,2,2⟩ plan1303 0 0 = true := by decide +kernel
theorem block1307_0_0 : evaluate ⟨16,2,2⟩ ⟨14,1,1⟩ plan1307 0 0 = true := by decide +kernel
theorem block1688_0_0 : evaluate ⟨16,2,2⟩ ⟨3,2,2⟩ plan1688 0 0 = true := by decide +kernel
theorem block1705_0_0 : evaluate ⟨16,2,2⟩ ⟨15,1,1⟩ plan1705 0 0 = true := by decide +kernel
theorem block2095_0_0 : evaluate ⟨16,2,2⟩ ⟨16,1,1⟩ plan2095 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
