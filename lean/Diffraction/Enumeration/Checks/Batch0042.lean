import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 8, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1380_0_0 : evaluate ⟨6,8,1⟩ ⟨5,3,1⟩ plan1380 0 0 = true := by decide +kernel
theorem block1648_0_0 : evaluate ⟨6,8,1⟩ ⟨3,7,1⟩ plan1648 0 0 = true := by decide +kernel
theorem block1649_0_0 : evaluate ⟨6,8,1⟩ ⟨5,2,1⟩ plan1649 0 0 = true := by decide +kernel
theorem block1873_0_0 : evaluate ⟨6,8,1⟩ ⟨6,3,1⟩ plan1873 0 0 = true := by decide +kernel
theorem block2030_0_0 : evaluate ⟨6,8,1⟩ ⟨3,8,1⟩ plan2030 0 0 = true := by decide +kernel
theorem block2034_0_0 : evaluate ⟨6,8,1⟩ ⟨5,1,1⟩ plan2034 0 0 = true := by decide +kernel
theorem block2264_0_0 : evaluate ⟨6,8,1⟩ ⟨6,2,1⟩ plan2264 0 0 = true := by decide +kernel
theorem block2533_0_0 : evaluate ⟨6,8,1⟩ ⟨6,1,1⟩ plan2533 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
