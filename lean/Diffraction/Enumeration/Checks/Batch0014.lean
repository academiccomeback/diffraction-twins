import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (10, 3, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1541_0_0 : evaluate ⟨10,3,1⟩ ⟨4,1,1⟩ plan1541 0 0 = true := by decide +kernel
theorem block1758_0_0 : evaluate ⟨10,3,1⟩ ⟨7,3,1⟩ plan1758 0 0 = true := by decide +kernel
theorem block1778_0_0 : evaluate ⟨10,3,1⟩ ⟨5,1,1⟩ plan1778 0 0 = true := by decide +kernel
theorem block1920_0_0 : evaluate ⟨10,3,1⟩ ⟨3,2,1⟩ plan1920 0 0 = true := by decide +kernel
theorem block1921_0_0 : evaluate ⟨10,3,1⟩ ⟨4,2,1⟩ plan1921 0 0 = true := by decide +kernel
theorem block1922_0_0 : evaluate ⟨10,3,1⟩ ⟨5,2,1⟩ plan1922 0 0 = true := by decide +kernel
theorem block1923_0_0 : evaluate ⟨10,3,1⟩ ⟨6,2,1⟩ plan1923 0 0 = true := by decide +kernel
theorem block1924_0_0 : evaluate ⟨10,3,1⟩ ⟨7,2,1⟩ plan1924 0 0 = true := by decide +kernel
theorem block1925_0_0 : evaluate ⟨10,3,1⟩ ⟨8,2,1⟩ plan1925 0 0 = true := by decide +kernel
theorem block1926_0_0 : evaluate ⟨10,3,1⟩ ⟨9,2,1⟩ plan1926 0 0 = true := by decide +kernel
theorem block1999_0_0 : evaluate ⟨10,3,1⟩ ⟨6,3,1⟩ plan1999 0 0 = true := by decide +kernel
theorem block2008_0_0 : evaluate ⟨10,3,1⟩ ⟨6,1,1⟩ plan2008 0 0 = true := by decide +kernel
theorem block2178_0_0 : evaluate ⟨10,3,1⟩ ⟨5,3,1⟩ plan2178 0 0 = true := by decide +kernel
theorem block2199_0_0 : evaluate ⟨10,3,1⟩ ⟨7,1,1⟩ plan2199 0 0 = true := by decide +kernel
theorem block2328_0_0 : evaluate ⟨10,3,1⟩ ⟨4,3,1⟩ plan2328 0 0 = true := by decide +kernel
theorem block2344_0_0 : evaluate ⟨10,3,1⟩ ⟨8,1,1⟩ plan2344 0 0 = true := by decide +kernel
theorem block2460_0_0 : evaluate ⟨10,3,1⟩ ⟨3,3,1⟩ plan2460 0 0 = true := by decide +kernel
theorem block2471_0_0 : evaluate ⟨10,3,1⟩ ⟨9,1,1⟩ plan2471 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
