import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 5, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1934_0_0 : evaluate ⟨4,5,2⟩ ⟨3,4,2⟩ plan1934 0 0 = true := by decide +kernel
theorem block1977_0_0 : evaluate ⟨4,5,2⟩ ⟨3,2,1⟩ plan1977 0 0 = true := by decide +kernel
theorem block2129_0_0 : evaluate ⟨4,5,2⟩ ⟨3,3,2⟩ plan2129 0 0 = true := by decide +kernel
theorem block2150_0_0 : evaluate ⟨4,5,2⟩ ⟨3,3,1⟩ plan2150 0 0 = true := by decide +kernel
theorem block2306_0_0 : evaluate ⟨4,5,2⟩ ⟨3,2,2⟩ plan2306 0 0 = true := by decide +kernel
theorem block2310_0_0 : evaluate ⟨4,5,2⟩ ⟨3,4,1⟩ plan2310 0 0 = true := by decide +kernel
theorem block2355_0_0 : evaluate ⟨4,5,2⟩ ⟨4,4,1⟩ plan2355 0 0 = true := by decide +kernel
theorem block2382_0_0 : evaluate ⟨4,5,2⟩ ⟨4,2,2⟩ plan2382 0 0 = true := by decide +kernel
theorem block2412_0_0 : evaluate ⟨4,5,2⟩ ⟨4,3,1⟩ plan2412 0 0 = true := by decide +kernel
theorem block2462_0_0 : evaluate ⟨4,5,2⟩ ⟨4,2,1⟩ plan2462 0 0 = true := by decide +kernel
theorem block2490_0_0 : evaluate ⟨4,5,2⟩ ⟨3,5,1⟩ plan2490 0 0 = true := by decide +kernel
theorem block2497_0_0 : evaluate ⟨4,5,2⟩ ⟨3,1,2⟩ plan2497 0 0 = true := by decide +kernel
theorem block2541_0_0 : evaluate ⟨4,5,2⟩ ⟨4,1,1⟩ plan2541 0 0 = true := by decide +kernel
theorem block2593_0_0 : evaluate ⟨4,5,2⟩ ⟨4,1,2⟩ plan2593 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
