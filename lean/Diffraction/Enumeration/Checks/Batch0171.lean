import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1880_0_0 : evaluate ⟨7,4,2⟩ ⟨6,1,1⟩ plan1880 0 0 = true := by decide +kernel
theorem block1987_0_0 : evaluate ⟨7,4,2⟩ ⟨4,4,1⟩ plan1987 0 0 = true := by decide +kernel
theorem block1998_0_0 : evaluate ⟨7,4,2⟩ ⟨5,1,2⟩ plan1998 0 0 = true := by decide +kernel
theorem block2140_0_0 : evaluate ⟨7,4,2⟩ ⟨3,4,1⟩ plan2140 0 0 = true := by decide +kernel
theorem block2163_0_0 : evaluate ⟨7,4,2⟩ ⟨6,1,2⟩ plan2163 0 0 = true := by decide +kernel
theorem block2220_0_0 : evaluate ⟨7,4,2⟩ ⟨7,2,1⟩ plan2220 0 0 = true := by decide +kernel
theorem block2393_0_0 : evaluate ⟨7,4,2⟩ ⟨7,1,2⟩ plan2393 0 0 = true := by decide +kernel
theorem block2494_0_0 : evaluate ⟨7,4,2⟩ ⟨7,1,1⟩ plan2494 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
