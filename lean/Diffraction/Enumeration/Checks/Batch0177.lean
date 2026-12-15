import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 6, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0339_0_0 : evaluate ⟨5,6,2⟩ ⟨4,5,2⟩ plan0339 0 0 = true := by decide +kernel
theorem block0371_2_0 : evaluate ⟨5,6,2⟩ ⟨3,2,1⟩ plan0371 2 0 = true := by decide +kernel
theorem block0371_2_1 : evaluate ⟨5,6,2⟩ ⟨3,2,1⟩ plan0371 2 1 = true := by decide +kernel
theorem block0371_2_2 : evaluate ⟨5,6,2⟩ ⟨3,2,1⟩ plan0371 2 2 = true := by decide +kernel
theorem block0371_2_3 : evaluate ⟨5,6,2⟩ ⟨3,2,1⟩ plan0371 2 3 = true := by decide +kernel
theorem block0687_0_0 : evaluate ⟨5,6,2⟩ ⟨4,4,2⟩ plan0687 0 0 = true := by decide +kernel
theorem block0721_2_0 : evaluate ⟨5,6,2⟩ ⟨3,3,1⟩ plan0721 2 0 = true := by decide +kernel
theorem block0721_2_1 : evaluate ⟨5,6,2⟩ ⟨3,3,1⟩ plan0721 2 1 = true := by decide +kernel
theorem block0721_1_1 : evaluate ⟨5,6,2⟩ ⟨3,3,1⟩ plan0721 1 1 = true := by decide +kernel
theorem block1031_0_0 : evaluate ⟨5,6,2⟩ ⟨5,3,2⟩ plan1031 0 0 = true := by decide +kernel
theorem block1117_0_0 : evaluate ⟨5,6,2⟩ ⟨4,1,1⟩ plan1117 0 0 = true := by decide +kernel
theorem block1188_0_0 : evaluate ⟨5,6,2⟩ ⟨3,5,2⟩ plan1188 0 0 = true := by decide +kernel
theorem block1190_0_0 : evaluate ⟨5,6,2⟩ ⟨4,3,2⟩ plan1190 0 0 = true := by decide +kernel
theorem block1218_1_0 : evaluate ⟨5,6,2⟩ ⟨3,4,1⟩ plan1218 1 0 = true := by decide +kernel
theorem block1218_1_1 : evaluate ⟨5,6,2⟩ ⟨3,4,1⟩ plan1218 1 1 = true := by decide +kernel
theorem block1229_0_0 : evaluate ⟨5,6,2⟩ ⟨4,2,1⟩ plan1229 0 0 = true := by decide +kernel
theorem block1296_0_0 : evaluate ⟨5,6,2⟩ ⟨3,4,2⟩ plan1296 0 0 = true := by decide +kernel
theorem block1300_0_0 : evaluate ⟨5,6,2⟩ ⟨4,3,1⟩ plan1300 0 0 = true := by decide +kernel
theorem block1419_0_0 : evaluate ⟨5,6,2⟩ ⟨3,3,2⟩ plan1419 0 0 = true := by decide +kernel
theorem block1436_1_0 : evaluate ⟨5,6,2⟩ ⟨4,4,1⟩ plan1436 1 0 = true := by decide +kernel
theorem block1436_1_1 : evaluate ⟨5,6,2⟩ ⟨4,4,1⟩ plan1436 1 1 = true := by decide +kernel
theorem block1543_0_0 : evaluate ⟨5,6,2⟩ ⟨5,5,1⟩ plan1543 0 0 = true := by decide +kernel
theorem block1580_0_0 : evaluate ⟨5,6,2⟩ ⟨3,2,2⟩ plan1580 0 0 = true := by decide +kernel
theorem block1582_0_0 : evaluate ⟨5,6,2⟩ ⟨4,5,1⟩ plan1582 0 0 = true := by decide +kernel
theorem block1682_0_0 : evaluate ⟨5,6,2⟩ ⟨4,2,2⟩ plan1682 0 0 = true := by decide +kernel
theorem block1693_0_0 : evaluate ⟨5,6,2⟩ ⟨3,5,1⟩ plan1693 0 0 = true := by decide +kernel
theorem block1771_0_0 : evaluate ⟨5,6,2⟩ ⟨5,4,1⟩ plan1771 0 0 = true := by decide +kernel
theorem block1782_0_0 : evaluate ⟨5,6,2⟩ ⟨4,6,1⟩ plan1782 0 0 = true := by decide +kernel
theorem block1790_0_0 : evaluate ⟨5,6,2⟩ ⟨3,1,2⟩ plan1790 0 0 = true := by decide +kernel
theorem block1879_0_0 : evaluate ⟨5,6,2⟩ ⟨5,2,2⟩ plan1879 0 0 = true := by decide +kernel
theorem block1995_0_0 : evaluate ⟨5,6,2⟩ ⟨5,3,1⟩ plan1995 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
