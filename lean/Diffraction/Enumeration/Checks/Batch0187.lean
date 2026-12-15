import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (15, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0692_3_5 : evaluate ⟨15,2,2⟩ ⟨8,2,1⟩ plan0692 3 5 = true := by decide +kernel
theorem block0692_3_6 : evaluate ⟨15,2,2⟩ ⟨8,2,1⟩ plan0692 3 6 = true := by decide +kernel
theorem block0692_3_7 : evaluate ⟨15,2,2⟩ ⟨8,2,1⟩ plan0692 3 7 = true := by decide +kernel
theorem block0693_0_0 : evaluate ⟨15,2,2⟩ ⟨10,1,2⟩ plan0693 0 0 = true := by decide +kernel
theorem block0694_0_0 : evaluate ⟨15,2,2⟩ ⟨10,2,1⟩ plan0694 0 0 = true := by decide +kernel
theorem block0700_1_0 : evaluate ⟨15,2,2⟩ ⟨7,1,2⟩ plan0700 1 0 = true := by decide +kernel
theorem block0700_2_2 : evaluate ⟨15,2,2⟩ ⟨7,1,2⟩ plan0700 2 2 = true := by decide +kernel
theorem block0700_2_3 : evaluate ⟨15,2,2⟩ ⟨7,1,2⟩ plan0700 2 3 = true := by decide +kernel
theorem block0701_1_0 : evaluate ⟨15,2,2⟩ ⟨7,2,1⟩ plan0701 1 0 = true := by decide +kernel
theorem block0701_2_2 : evaluate ⟨15,2,2⟩ ⟨7,2,1⟩ plan0701 2 2 = true := by decide +kernel
theorem block0701_2_3 : evaluate ⟨15,2,2⟩ ⟨7,2,1⟩ plan0701 2 3 = true := by decide +kernel
theorem block0702_0_0 : evaluate ⟨15,2,2⟩ ⟨11,1,2⟩ plan0702 0 0 = true := by decide +kernel
theorem block0703_0_0 : evaluate ⟨15,2,2⟩ ⟨11,2,1⟩ plan0703 0 0 = true := by decide +kernel
theorem block0708_0_0 : evaluate ⟨15,2,2⟩ ⟨6,1,2⟩ plan0708 0 0 = true := by decide +kernel
theorem block0709_0_0 : evaluate ⟨15,2,2⟩ ⟨6,2,1⟩ plan0709 0 0 = true := by decide +kernel
theorem block0710_0_0 : evaluate ⟨15,2,2⟩ ⟨12,1,2⟩ plan0710 0 0 = true := by decide +kernel
theorem block0711_0_0 : evaluate ⟨15,2,2⟩ ⟨12,2,1⟩ plan0711 0 0 = true := by decide +kernel
theorem block0713_0_0 : evaluate ⟨15,2,2⟩ ⟨5,1,2⟩ plan0713 0 0 = true := by decide +kernel
theorem block0714_0_0 : evaluate ⟨15,2,2⟩ ⟨5,2,1⟩ plan0714 0 0 = true := by decide +kernel
theorem block0715_0_0 : evaluate ⟨15,2,2⟩ ⟨13,1,2⟩ plan0715 0 0 = true := by decide +kernel
theorem block0716_0_0 : evaluate ⟨15,2,2⟩ ⟨13,2,1⟩ plan0716 0 0 = true := by decide +kernel
theorem block0729_0_0 : evaluate ⟨15,2,2⟩ ⟨4,1,2⟩ plan0729 0 0 = true := by decide +kernel
theorem block0730_0_0 : evaluate ⟨15,2,2⟩ ⟨4,2,1⟩ plan0730 0 0 = true := by decide +kernel
theorem block0731_0_0 : evaluate ⟨15,2,2⟩ ⟨14,1,2⟩ plan0731 0 0 = true := by decide +kernel
theorem block0732_0_0 : evaluate ⟨15,2,2⟩ ⟨14,2,1⟩ plan0732 0 0 = true := by decide +kernel
theorem block0735_0_0 : evaluate ⟨15,2,2⟩ ⟨3,1,2⟩ plan0735 0 0 = true := by decide +kernel
theorem block0736_0_0 : evaluate ⟨15,2,2⟩ ⟨3,2,1⟩ plan0736 0 0 = true := by decide +kernel
theorem block0741_0_0 : evaluate ⟨15,2,2⟩ ⟨6,2,2⟩ plan0741 0 0 = true := by decide +kernel
theorem block0745_0_0 : evaluate ⟨15,2,2⟩ ⟨11,1,1⟩ plan0745 0 0 = true := by decide +kernel
theorem block1089_0_0 : evaluate ⟨15,2,2⟩ ⟨5,2,2⟩ plan1089 0 0 = true := by decide +kernel
theorem block1092_0_0 : evaluate ⟨15,2,2⟩ ⟨12,1,1⟩ plan1092 0 0 = true := by decide +kernel
theorem block1479_0_0 : evaluate ⟨15,2,2⟩ ⟨4,2,2⟩ plan1479 0 0 = true := by decide +kernel
theorem block1494_0_0 : evaluate ⟨15,2,2⟩ ⟨13,1,1⟩ plan1494 0 0 = true := by decide +kernel
theorem block1823_0_0 : evaluate ⟨15,2,2⟩ ⟨3,2,2⟩ plan1823 0 0 = true := by decide +kernel
theorem block1831_0_0 : evaluate ⟨15,2,2⟩ ⟨14,1,1⟩ plan1831 0 0 = true := by decide +kernel
theorem block2234_0_0 : evaluate ⟨15,2,2⟩ ⟨15,1,1⟩ plan2234 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
