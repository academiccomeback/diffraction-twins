import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (15, 3, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0135_0_0 : evaluate ⟨15,3,1⟩ ⟨4,1,1⟩ plan0135 0 0 = true := by decide +kernel
theorem block0171_0_0 : evaluate ⟨15,3,1⟩ ⟨12,3,1⟩ plan0171 0 0 = true := by decide +kernel
theorem block0173_0_0 : evaluate ⟨15,3,1⟩ ⟨5,1,1⟩ plan0173 0 0 = true := by decide +kernel
theorem block0286_0_0 : evaluate ⟨15,3,1⟩ ⟨11,3,1⟩ plan0286 0 0 = true := by decide +kernel
theorem block0288_0_0 : evaluate ⟨15,3,1⟩ ⟨6,1,1⟩ plan0288 0 0 = true := by decide +kernel
theorem block0439_0_0 : evaluate ⟨15,3,1⟩ ⟨10,3,1⟩ plan0439 0 0 = true := by decide +kernel
theorem block0443_0_0 : evaluate ⟨15,3,1⟩ ⟨7,1,1⟩ plan0443 0 0 = true := by decide +kernel
theorem block0593_0_0 : evaluate ⟨15,3,1⟩ ⟨9,3,1⟩ plan0593 0 0 = true := by decide +kernel
theorem block0595_0_0 : evaluate ⟨15,3,1⟩ ⟨8,1,1⟩ plan0595 0 0 = true := by decide +kernel
theorem block0662_0_0 : evaluate ⟨15,3,1⟩ ⟨3,2,1⟩ plan0662 0 0 = true := by decide +kernel
theorem block0663_0_0 : evaluate ⟨15,3,1⟩ ⟨4,2,1⟩ plan0663 0 0 = true := by decide +kernel
theorem block0664_0_0 : evaluate ⟨15,3,1⟩ ⟨5,2,1⟩ plan0664 0 0 = true := by decide +kernel
theorem block0665_0_0 : evaluate ⟨15,3,1⟩ ⟨6,2,1⟩ plan0665 0 0 = true := by decide +kernel
theorem block0666_0_0 : evaluate ⟨15,3,1⟩ ⟨7,2,1⟩ plan0666 0 0 = true := by decide +kernel
theorem block0667_0_0 : evaluate ⟨15,3,1⟩ ⟨8,2,1⟩ plan0667 0 0 = true := by decide +kernel
theorem block0668_0_0 : evaluate ⟨15,3,1⟩ ⟨9,2,1⟩ plan0668 0 0 = true := by decide +kernel
theorem block0669_0_0 : evaluate ⟨15,3,1⟩ ⟨10,2,1⟩ plan0669 0 0 = true := by decide +kernel
theorem block0670_0_0 : evaluate ⟨15,3,1⟩ ⟨11,2,1⟩ plan0670 0 0 = true := by decide +kernel
theorem block0671_0_0 : evaluate ⟨15,3,1⟩ ⟨12,2,1⟩ plan0671 0 0 = true := by decide +kernel
theorem block0672_0_0 : evaluate ⟨15,3,1⟩ ⟨13,2,1⟩ plan0672 0 0 = true := by decide +kernel
theorem block0673_0_0 : evaluate ⟨15,3,1⟩ ⟨14,2,1⟩ plan0673 0 0 = true := by decide +kernel
theorem block0805_0_0 : evaluate ⟨15,3,1⟩ ⟨8,3,1⟩ plan0805 0 0 = true := by decide +kernel
theorem block0808_0_0 : evaluate ⟨15,3,1⟩ ⟨9,1,1⟩ plan0808 0 0 = true := by decide +kernel
theorem block1090_0_0 : evaluate ⟨15,3,1⟩ ⟨7,3,1⟩ plan1090 0 0 = true := by decide +kernel
theorem block1093_0_0 : evaluate ⟨15,3,1⟩ ⟨10,1,1⟩ plan1093 0 0 = true := by decide +kernel
theorem block1306_0_0 : evaluate ⟨15,3,1⟩ ⟨6,3,1⟩ plan1306 0 0 = true := by decide +kernel
theorem block1310_0_0 : evaluate ⟨15,3,1⟩ ⟨11,1,1⟩ plan1310 0 0 = true := by decide +kernel
theorem block1591_0_0 : evaluate ⟨15,3,1⟩ ⟨5,3,1⟩ plan1591 0 0 = true := by decide +kernel
theorem block1593_0_0 : evaluate ⟨15,3,1⟩ ⟨12,1,1⟩ plan1593 0 0 = true := by decide +kernel
theorem block1824_0_0 : evaluate ⟨15,3,1⟩ ⟨4,3,1⟩ plan1824 0 0 = true := by decide +kernel
theorem block1832_0_0 : evaluate ⟨15,3,1⟩ ⟨13,1,1⟩ plan1832 0 0 = true := by decide +kernel
theorem block2047_0_0 : evaluate ⟨15,3,1⟩ ⟨3,3,1⟩ plan2047 0 0 = true := by decide +kernel
theorem block2048_0_0 : evaluate ⟨15,3,1⟩ ⟨14,1,1⟩ plan2048 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
