import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1882_0_0 : evaluate ⟨6,3,2⟩ ⟨4,1,1⟩ plan1882 0 0 = true := by decide +kernel
theorem block1953_0_0 : evaluate ⟨6,3,2⟩ ⟨5,2,2⟩ plan1953 0 0 = true := by decide +kernel
theorem block1982_0_0 : evaluate ⟨6,3,2⟩ ⟨3,2,1⟩ plan1982 0 0 = true := by decide +kernel
theorem block2135_0_0 : evaluate ⟨6,3,2⟩ ⟨4,2,2⟩ plan2135 0 0 = true := by decide +kernel
theorem block2160_0_0 : evaluate ⟨6,3,2⟩ ⟨4,2,1⟩ plan2160 0 0 = true := by decide +kernel
theorem block2307_0_0 : evaluate ⟨6,3,2⟩ ⟨3,2,2⟩ plan2307 0 0 = true := by decide +kernel
theorem block2313_0_0 : evaluate ⟨6,3,2⟩ ⟨5,2,1⟩ plan2313 0 0 = true := by decide +kernel
theorem block2348_0_0 : evaluate ⟨6,3,2⟩ ⟨5,3,1⟩ plan2348 0 0 = true := by decide +kernel
theorem block2361_0_0 : evaluate ⟨6,3,2⟩ ⟨3,1,2⟩ plan2361 0 0 = true := by decide +kernel
theorem block2375_0_0 : evaluate ⟨6,3,2⟩ ⟨3,3,2⟩ plan2375 0 0 = true := by decide +kernel
theorem block2384_0_0 : evaluate ⟨6,3,2⟩ ⟨5,1,1⟩ plan2384 0 0 = true := by decide +kernel
theorem block2406_0_0 : evaluate ⟨6,3,2⟩ ⟨4,3,1⟩ plan2406 0 0 = true := by decide +kernel
theorem block2417_0_0 : evaluate ⟨6,3,2⟩ ⟨4,1,2⟩ plan2417 0 0 = true := by decide +kernel
theorem block2465_0_0 : evaluate ⟨6,3,2⟩ ⟨3,3,1⟩ plan2465 0 0 = true := by decide +kernel
theorem block2466_0_0 : evaluate ⟨6,3,2⟩ ⟨5,1,2⟩ plan2466 0 0 = true := by decide +kernel
theorem block2499_0_0 : evaluate ⟨6,3,2⟩ ⟨6,2,1⟩ plan2499 0 0 = true := by decide +kernel
theorem block2594_0_0 : evaluate ⟨6,3,2⟩ ⟨6,1,1⟩ plan2594 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
