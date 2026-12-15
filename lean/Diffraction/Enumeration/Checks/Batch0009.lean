import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 3, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1875_0_0 : evaluate ⟨9,3,1⟩ ⟨4,1,1⟩ plan1875 0 0 = true := by decide +kernel
theorem block2069_0_0 : evaluate ⟨9,3,1⟩ ⟨6,3,1⟩ plan2069 0 0 = true := by decide +kernel
theorem block2078_0_0 : evaluate ⟨9,3,1⟩ ⟨5,1,1⟩ plan2078 0 0 = true := by decide +kernel
theorem block2121_0_0 : evaluate ⟨9,3,1⟩ ⟨3,2,1⟩ plan2121 0 0 = true := by decide +kernel
theorem block2122_0_0 : evaluate ⟨9,3,1⟩ ⟨4,2,1⟩ plan2122 0 0 = true := by decide +kernel
theorem block2123_0_0 : evaluate ⟨9,3,1⟩ ⟨5,2,1⟩ plan2123 0 0 = true := by decide +kernel
theorem block2124_0_0 : evaluate ⟨9,3,1⟩ ⟨6,2,1⟩ plan2124 0 0 = true := by decide +kernel
theorem block2125_0_0 : evaluate ⟨9,3,1⟩ ⟨7,2,1⟩ plan2125 0 0 = true := by decide +kernel
theorem block2126_0_0 : evaluate ⟨9,3,1⟩ ⟨8,2,1⟩ plan2126 0 0 = true := by decide +kernel
theorem block2261_0_0 : evaluate ⟨9,3,1⟩ ⟨5,3,1⟩ plan2261 0 0 = true := by decide +kernel
theorem block2267_0_0 : evaluate ⟨9,3,1⟩ ⟨6,1,1⟩ plan2267 0 0 = true := by decide +kernel
theorem block2408_0_0 : evaluate ⟨9,3,1⟩ ⟨4,3,1⟩ plan2408 0 0 = true := by decide +kernel
theorem block2419_0_0 : evaluate ⟨9,3,1⟩ ⟨7,1,1⟩ plan2419 0 0 = true := by decide +kernel
theorem block2513_0_0 : evaluate ⟨9,3,1⟩ ⟨3,3,1⟩ plan2513 0 0 = true := by decide +kernel
theorem block2515_0_0 : evaluate ⟨9,3,1⟩ ⟨8,1,1⟩ plan2515 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
