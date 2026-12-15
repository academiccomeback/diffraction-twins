import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_3_473 : (atRow 146).slice 0 3 473 479 = true := by decide +kernel
theorem six146_0_0_3_479 : (atRow 146).slice 0 3 479 512 = true := by decide +kernel
theorem six146_0_0_3_512 : (atRow 146).slice 0 3 512 517 = true := by decide +kernel
theorem six146_0_0_3_517 : (atRow 146).slice 0 3 517 549 = true := by decide +kernel
theorem six146_0_0_3_549 : (atRow 146).slice 0 3 549 553 = true := by decide +kernel
theorem six146_0_0_3_553 : (atRow 146).slice 0 3 553 582 = true := by decide +kernel
theorem six146_0_0_3_582 : (atRow 146).slice 0 3 582 587 = true := by decide +kernel
theorem six146_0_0_3_587 : (atRow 146).slice 0 3 587 590 = true := by decide +kernel

end Diffraction.Optics.Checks
