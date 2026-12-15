import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1736_0_0 : evaluate ⟨4,4,3⟩ ⟨3,3,3⟩ plan1736 0 0 = true := by decide +kernel
theorem block1761_0_0 : evaluate ⟨4,4,3⟩ ⟨3,2,1⟩ plan1761 0 0 = true := by decide +kernel
theorem block1762_0_0 : evaluate ⟨4,4,3⟩ ⟨4,3,2⟩ plan1762 0 0 = true := by decide +kernel
theorem block1889_0_0 : evaluate ⟨4,4,3⟩ ⟨3,2,2⟩ plan1889 0 0 = true := by decide +kernel
theorem block1890_0_0 : evaluate ⟨4,4,3⟩ ⟨3,3,2⟩ plan1890 0 0 = true := by decide +kernel
theorem block2003_0_0 : evaluate ⟨4,4,3⟩ ⟨3,4,2⟩ plan2003 0 0 = true := by decide +kernel
theorem block2015_0_0 : evaluate ⟨4,4,3⟩ ⟨3,1,2⟩ plan2015 0 0 = true := by decide +kernel
theorem block2149_0_0 : evaluate ⟨4,4,3⟩ ⟨3,2,3⟩ plan2149 0 0 = true := by decide +kernel
theorem block2180_0_0 : evaluate ⟨4,4,3⟩ ⟨3,3,1⟩ plan2180 0 0 = true := by decide +kernel
theorem block2181_0_0 : evaluate ⟨4,4,3⟩ ⟨4,2,2⟩ plan2181 0 0 = true := by decide +kernel
theorem block2410_0_0 : evaluate ⟨4,4,3⟩ ⟨4,2,1⟩ plan2410 0 0 = true := by decide +kernel
theorem block2411_0_0 : evaluate ⟨4,4,3⟩ ⟨4,3,1⟩ plan2411 0 0 = true := by decide +kernel
theorem block2441_0_0 : evaluate ⟨4,4,3⟩ ⟨4,1,1⟩ plan2441 0 0 = true := by decide +kernel
theorem block2472_0_0 : evaluate ⟨4,4,3⟩ ⟨3,4,1⟩ plan2472 0 0 = true := by decide +kernel
theorem block2479_0_0 : evaluate ⟨4,4,3⟩ ⟨3,1,3⟩ plan2479 0 0 = true := by decide +kernel
theorem block2480_0_0 : evaluate ⟨4,4,3⟩ ⟨4,1,2⟩ plan2480 0 0 = true := by decide +kernel
theorem block2535_0_0 : evaluate ⟨4,4,3⟩ ⟨4,1,3⟩ plan2535 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
