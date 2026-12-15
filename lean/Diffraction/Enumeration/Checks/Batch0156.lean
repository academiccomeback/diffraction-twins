import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (10, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0611_0_0 : evaluate ⟨10,2,2⟩ ⟨4,1,1⟩ plan0611 0 0 = true := by decide +kernel
theorem block1006_0_0 : evaluate ⟨10,2,2⟩ ⟨7,2,2⟩ plan1006 0 0 = true := by decide +kernel
theorem block1016_0_0 : evaluate ⟨10,2,2⟩ ⟨5,1,1⟩ plan1016 0 0 = true := by decide +kernel
theorem block1323_0_0 : evaluate ⟨10,2,2⟩ ⟨6,2,2⟩ plan1323 0 0 = true := by decide +kernel
theorem block1330_0_0 : evaluate ⟨10,2,2⟩ ⟨6,1,1⟩ plan1330 0 0 = true := by decide +kernel
theorem block1757_0_0 : evaluate ⟨10,2,2⟩ ⟨5,2,2⟩ plan1757 0 0 = true := by decide +kernel
theorem block1777_0_0 : evaluate ⟨10,2,2⟩ ⟨7,1,1⟩ plan1777 0 0 = true := by decide +kernel
theorem block1942_0_0 : evaluate ⟨10,2,2⟩ ⟨6,1,2⟩ plan1942 0 0 = true := by decide +kernel
theorem block1943_0_0 : evaluate ⟨10,2,2⟩ ⟨6,2,1⟩ plan1943 0 0 = true := by decide +kernel
theorem block1944_0_0 : evaluate ⟨10,2,2⟩ ⟨7,1,2⟩ plan1944 0 0 = true := by decide +kernel
theorem block1945_0_0 : evaluate ⟨10,2,2⟩ ⟨7,2,1⟩ plan1945 0 0 = true := by decide +kernel
theorem block1961_0_0 : evaluate ⟨10,2,2⟩ ⟨5,1,2⟩ plan1961 0 0 = true := by decide +kernel
theorem block1962_0_0 : evaluate ⟨10,2,2⟩ ⟨5,2,1⟩ plan1962 0 0 = true := by decide +kernel
theorem block1963_0_0 : evaluate ⟨10,2,2⟩ ⟨8,1,2⟩ plan1963 0 0 = true := by decide +kernel
theorem block1964_0_0 : evaluate ⟨10,2,2⟩ ⟨8,2,1⟩ plan1964 0 0 = true := by decide +kernel
theorem block1972_0_0 : evaluate ⟨10,2,2⟩ ⟨4,1,2⟩ plan1972 0 0 = true := by decide +kernel
theorem block1973_0_0 : evaluate ⟨10,2,2⟩ ⟨4,2,1⟩ plan1973 0 0 = true := by decide +kernel
theorem block1974_0_0 : evaluate ⟨10,2,2⟩ ⟨9,1,2⟩ plan1974 0 0 = true := by decide +kernel
theorem block1975_0_0 : evaluate ⟨10,2,2⟩ ⟨9,2,1⟩ plan1975 0 0 = true := by decide +kernel
theorem block1990_0_0 : evaluate ⟨10,2,2⟩ ⟨3,1,2⟩ plan1990 0 0 = true := by decide +kernel
theorem block1991_0_0 : evaluate ⟨10,2,2⟩ ⟨3,2,1⟩ plan1991 0 0 = true := by decide +kernel
theorem block2063_0_0 : evaluate ⟨10,2,2⟩ ⟨4,2,2⟩ plan2063 0 0 = true := by decide +kernel
theorem block2072_0_0 : evaluate ⟨10,2,2⟩ ⟨8,1,1⟩ plan2072 0 0 = true := by decide +kernel
theorem block2327_0_0 : evaluate ⟨10,2,2⟩ ⟨3,2,2⟩ plan2327 0 0 = true := by decide +kernel
theorem block2343_0_0 : evaluate ⟨10,2,2⟩ ⟨9,1,1⟩ plan2343 0 0 = true := by decide +kernel
theorem block2539_0_0 : evaluate ⟨10,2,2⟩ ⟨10,1,1⟩ plan2539 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
