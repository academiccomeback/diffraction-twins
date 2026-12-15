import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0954_0_0 : evaluate ⟨8,3,3⟩ ⟨4,2,3⟩ plan0954 0 0 = true := by decide +kernel
theorem block0955_0_0 : evaluate ⟨8,3,3⟩ ⟨4,3,2⟩ plan0955 0 0 = true := by decide +kernel
theorem block0974_1_0 : evaluate ⟨8,3,3⟩ ⟨6,1,2⟩ plan0974 1 0 = true := by decide +kernel
theorem block0974_2_2 : evaluate ⟨8,3,3⟩ ⟨6,1,2⟩ plan0974 2 2 = true := by decide +kernel
theorem block0974_2_3 : evaluate ⟨8,3,3⟩ ⟨6,1,2⟩ plan0974 2 3 = true := by decide +kernel
theorem block0975_1_0 : evaluate ⟨8,3,3⟩ ⟨6,2,1⟩ plan0975 1 0 = true := by decide +kernel
theorem block0975_2_2 : evaluate ⟨8,3,3⟩ ⟨6,2,1⟩ plan0975 2 2 = true := by decide +kernel
theorem block0975_2_3 : evaluate ⟨8,3,3⟩ ⟨6,2,1⟩ plan0975 2 3 = true := by decide +kernel
theorem block1445_0_0 : evaluate ⟨8,3,3⟩ ⟨3,2,3⟩ plan1445 0 0 = true := by decide +kernel
theorem block1446_0_0 : evaluate ⟨8,3,3⟩ ⟨3,3,2⟩ plan1446 0 0 = true := by decide +kernel
theorem block1468_0_0 : evaluate ⟨8,3,3⟩ ⟨5,1,3⟩ plan1468 0 0 = true := by decide +kernel
theorem block1469_0_0 : evaluate ⟨8,3,3⟩ ⟨5,3,1⟩ plan1469 0 0 = true := by decide +kernel
theorem block1470_0_0 : evaluate ⟨8,3,3⟩ ⟨7,1,2⟩ plan1470 0 0 = true := by decide +kernel
theorem block1471_0_0 : evaluate ⟨8,3,3⟩ ⟨7,2,1⟩ plan1471 0 0 = true := by decide +kernel
theorem block1485_0_0 : evaluate ⟨8,3,3⟩ ⟨6,1,3⟩ plan1485 0 0 = true := by decide +kernel
theorem block1486_0_0 : evaluate ⟨8,3,3⟩ ⟨6,3,1⟩ plan1486 0 0 = true := by decide +kernel
theorem block1502_0_0 : evaluate ⟨8,3,3⟩ ⟨4,1,3⟩ plan1502 0 0 = true := by decide +kernel
theorem block1503_0_0 : evaluate ⟨8,3,3⟩ ⟨4,3,1⟩ plan1503 0 0 = true := by decide +kernel
theorem block1507_0_0 : evaluate ⟨8,3,3⟩ ⟨7,1,3⟩ plan1507 0 0 = true := by decide +kernel
theorem block1508_0_0 : evaluate ⟨8,3,3⟩ ⟨7,3,1⟩ plan1508 0 0 = true := by decide +kernel
theorem block1527_0_0 : evaluate ⟨8,3,3⟩ ⟨3,1,3⟩ plan1527 0 0 = true := by decide +kernel
theorem block1528_0_0 : evaluate ⟨8,3,3⟩ ⟨3,3,1⟩ plan1528 0 0 = true := by decide +kernel
theorem block1549_0_0 : evaluate ⟨8,3,3⟩ ⟨3,3,3⟩ plan1549 0 0 = true := by decide +kernel
theorem block1560_0_0 : evaluate ⟨8,3,3⟩ ⟨7,1,1⟩ plan1560 0 0 = true := by decide +kernel
theorem block2023_0_0 : evaluate ⟨8,3,3⟩ ⟨8,1,2⟩ plan2023 0 0 = true := by decide +kernel
theorem block2024_0_0 : evaluate ⟨8,3,3⟩ ⟨8,2,1⟩ plan2024 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
