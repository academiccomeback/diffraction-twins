import Diffraction.Optics.Windows
import Diffraction.Optics.Checks.Six5Block000
import Diffraction.Optics.Checks.Six5Block001
import Diffraction.Optics.Checks.Six5Block002
import Diffraction.Optics.Checks.Six5Block003
import Diffraction.Optics.Checks.Six5Block004
import Diffraction.Optics.Checks.Six5Block005
import Diffraction.Optics.Checks.Six5Block006
import Diffraction.Optics.Checks.Six5Block007
import Diffraction.Optics.Checks.Six5Block008
import Diffraction.Optics.Checks.Six5Block009
import Diffraction.Optics.Checks.Six5Block010
import Diffraction.Optics.Checks.Six5Block011
import Diffraction.Optics.Checks.Six5Block012
import Diffraction.Optics.Checks.Six5Block013
import Diffraction.Optics.Checks.Six5Block014
import Diffraction.Optics.Checks.Six5Block015
import Diffraction.Optics.Checks.Six5Block016

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

private theorem six5_0_0_0_full : Segment (atRow 5) 0 0 0 (keys (atRow 5).n 0) :=
  (segment (by decide +kernel) (slab_union (slab_union (slab_union (slab_union (slab_union (slab_leaf six5_0_0_0_0_0) (slab_leaf six5_0_0_0_0_1)) (slab_union (slab_leaf six5_0_0_0_0_2) (slab_leaf six5_0_0_0_0_3))) (slab_union (slab_union (slab_leaf six5_0_0_0_0_4) (slab_leaf six5_0_0_0_0_5)) (slab_union (slab_leaf six5_0_0_0_0_6) (slab_leaf six5_0_0_0_0_7)))) (slab_union (slab_union (slab_union (slab_leaf six5_0_0_0_0_8) (slab_leaf six5_0_0_0_0_9)) (slab_union (slab_leaf six5_0_0_0_0_10) (slab_leaf six5_0_0_0_0_11))) (slab_union (slab_union (slab_leaf six5_0_0_0_0_12) (slab_leaf six5_0_0_0_0_13)) (slab_union (slab_leaf six5_0_0_0_0_14) (slab_leaf six5_0_0_0_0_15))))) (slab_union (slab_union (slab_union (slab_union (slab_leaf six5_0_0_0_0_16) (slab_leaf six5_0_0_0_0_17)) (slab_union (slab_leaf six5_0_0_0_0_18) (slab_leaf six5_0_0_0_0_19))) (slab_union (slab_union (slab_leaf six5_0_0_0_0_20) (slab_leaf six5_0_0_0_0_21)) (slab_union (slab_leaf six5_0_0_0_0_22) (slab_leaf six5_0_0_0_0_23)))) (slab_union (slab_union (slab_union (slab_leaf six5_0_0_0_0_24) (slab_leaf six5_0_0_0_0_25)) (slab_union (slab_leaf six5_0_0_0_0_26) (slab_leaf six5_0_0_0_0_27))) (slab_union (slab_union (slab_leaf six5_0_0_0_0_28) (slab_leaf six5_0_0_0_0_29)) (slab_union (slab_leaf six5_0_0_0_0_30) (slab_leaf six5_0_0_0_0_31)))))))

private theorem six5_0_0_1_full : Segment (atRow 5) 0 1 0 (keys (atRow 5).n 1) :=
  (segment_leaf six5_0_0_1_0)

private theorem six5_0_0_2_full : Segment (atRow 5) 0 2 0 (keys (atRow 5).n 2) :=
  (segment_union (segment_leaf six5_0_0_2_0) (segment_leaf six5_0_0_2_450))

private theorem six5_0_0_3_full : Segment (atRow 5) 0 3 0 (keys (atRow 5).n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six5_0_0_3_0) (segment_leaf six5_0_0_3_90)) (segment_union (segment_leaf six5_0_0_3_180) (segment_union (segment_leaf six5_0_0_3_270) (segment_leaf six5_0_0_3_360)))) (segment_union (segment_union (segment_leaf six5_0_0_3_450) (segment_leaf six5_0_0_3_540)) (segment_union (segment_leaf six5_0_0_3_630) (segment_union (segment_leaf six5_0_0_3_720) (segment_leaf six5_0_0_3_810)))))

private theorem six5_0_0_ready : Works (atRow 5) 0 :=
  works_three (by decide +kernel) six5_0_0_0_full six5_0_0_1_full six5_0_0_2_full six5_0_0_3_full

private theorem six5_0_1_0_full : Segment (atRow 5).swap 1 0 0 (keys (atRow 5).swap.n 0) :=
  (segment_leaf six5_0_1_0_0)

private theorem six5_0_1_1_full : Segment (atRow 5).swap 1 1 0 (keys (atRow 5).swap.n 1) :=
  (segment_leaf six5_0_1_1_0)

private theorem six5_0_1_2_full : Segment (atRow 5).swap 1 2 0 (keys (atRow 5).swap.n 2) :=
  (segment_union (segment_leaf six5_0_1_2_0) (segment_leaf six5_0_1_2_450))

private theorem six5_0_1_ready : Works (atRow 5).swap 1 :=
  works_two (by decide +kernel) six5_0_1_0_full six5_0_1_1_full six5_0_1_2_full

private theorem six5_1_0_0_full : Segment (atRow 5).turn 0 0 0 (keys (atRow 5).turn.n 0) :=
  (segment (by decide +kernel) (slab_union (slab_union (slab_union (slab_union (slab_union (slab_leaf six5_1_0_0_0_0) (slab_leaf six5_1_0_0_0_1)) (slab_union (slab_leaf six5_1_0_0_0_2) (slab_leaf six5_1_0_0_0_3))) (slab_union (slab_union (slab_leaf six5_1_0_0_0_4) (slab_leaf six5_1_0_0_0_5)) (slab_union (slab_leaf six5_1_0_0_0_6) (slab_leaf six5_1_0_0_0_7)))) (slab_union (slab_union (slab_union (slab_leaf six5_1_0_0_0_8) (slab_leaf six5_1_0_0_0_9)) (slab_union (slab_leaf six5_1_0_0_0_10) (slab_leaf six5_1_0_0_0_11))) (slab_union (slab_union (slab_leaf six5_1_0_0_0_12) (slab_leaf six5_1_0_0_0_13)) (slab_union (slab_leaf six5_1_0_0_0_14) (slab_leaf six5_1_0_0_0_15))))) (slab_union (slab_union (slab_union (slab_union (slab_leaf six5_1_0_0_0_16) (slab_leaf six5_1_0_0_0_17)) (slab_union (slab_leaf six5_1_0_0_0_18) (slab_leaf six5_1_0_0_0_19))) (slab_union (slab_union (slab_leaf six5_1_0_0_0_20) (slab_leaf six5_1_0_0_0_21)) (slab_union (slab_leaf six5_1_0_0_0_22) (slab_leaf six5_1_0_0_0_23)))) (slab_union (slab_union (slab_union (slab_leaf six5_1_0_0_0_24) (slab_leaf six5_1_0_0_0_25)) (slab_union (slab_leaf six5_1_0_0_0_26) (slab_leaf six5_1_0_0_0_27))) (slab_union (slab_union (slab_leaf six5_1_0_0_0_28) (slab_leaf six5_1_0_0_0_29)) (slab_union (slab_leaf six5_1_0_0_0_30) (slab_leaf six5_1_0_0_0_31)))))))

private theorem six5_1_0_1_full : Segment (atRow 5).turn 0 1 0 (keys (atRow 5).turn.n 1) :=
  (segment_leaf six5_1_0_1_0)

private theorem six5_1_0_2_full : Segment (atRow 5).turn 0 2 0 (keys (atRow 5).turn.n 2) :=
  (segment_union (segment_leaf six5_1_0_2_0) (segment_leaf six5_1_0_2_450))

private theorem six5_1_0_3_full : Segment (atRow 5).turn 0 3 0 (keys (atRow 5).turn.n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six5_1_0_3_0) (segment_leaf six5_1_0_3_90)) (segment_union (segment_leaf six5_1_0_3_180) (segment_union (segment_leaf six5_1_0_3_270) (segment_leaf six5_1_0_3_360)))) (segment_union (segment_union (segment_leaf six5_1_0_3_450) (segment_leaf six5_1_0_3_540)) (segment_union (segment_leaf six5_1_0_3_630) (segment_union (segment_leaf six5_1_0_3_720) (segment_leaf six5_1_0_3_810)))))

private theorem six5_1_0_ready : Works (atRow 5).turn 0 :=
  works_three (by decide +kernel) six5_1_0_0_full six5_1_0_1_full six5_1_0_2_full six5_1_0_3_full

private theorem six5_1_1_0_full : Segment (atRow 5).turn.swap 1 0 0 (keys (atRow 5).turn.swap.n 0) :=
  (segment_leaf six5_1_1_0_0)

private theorem six5_1_1_1_full : Segment (atRow 5).turn.swap 1 1 0 (keys (atRow 5).turn.swap.n 1) :=
  (segment_leaf six5_1_1_1_0)

private theorem six5_1_1_2_full : Segment (atRow 5).turn.swap 1 2 0 (keys (atRow 5).turn.swap.n 2) :=
  (segment_union (segment_leaf six5_1_1_2_0) (segment_leaf six5_1_1_2_450))

private theorem six5_1_1_ready : Works (atRow 5).turn.swap 1 :=
  works_two (by decide +kernel) six5_1_1_0_full six5_1_1_1_full six5_1_1_2_full

private theorem six5_2_0_0_full : Segment (atRow 5).reflect 0 0 0 (keys (atRow 5).reflect.n 0) :=
  (segment_leaf six5_2_0_0_0)

private theorem six5_2_0_1_full : Segment (atRow 5).reflect 0 1 0 (keys (atRow 5).reflect.n 1) :=
  (segment_leaf six5_2_0_1_0)

private theorem six5_2_0_2_full : Segment (atRow 5).reflect 0 2 0 (keys (atRow 5).reflect.n 2) :=
  (segment_union (segment_leaf six5_2_0_2_0) (segment_leaf six5_2_0_2_450))

private theorem six5_2_0_3_full : Segment (atRow 5).reflect 0 3 0 (keys (atRow 5).reflect.n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six5_2_0_3_0) (segment_leaf six5_2_0_3_90)) (segment_union (segment_leaf six5_2_0_3_180) (segment_union (segment_leaf six5_2_0_3_270) (segment_leaf six5_2_0_3_360)))) (segment_union (segment_union (segment_leaf six5_2_0_3_450) (segment_leaf six5_2_0_3_540)) (segment_union (segment_leaf six5_2_0_3_630) (segment_union (segment_leaf six5_2_0_3_720) (segment_leaf six5_2_0_3_810)))))

private theorem six5_2_0_ready : Works (atRow 5).reflect 0 :=
  works_three (by decide +kernel) six5_2_0_0_full six5_2_0_1_full six5_2_0_2_full six5_2_0_3_full

private theorem six5_2_1_0_full : Segment (atRow 5).reflect.swap 1 0 0 (keys (atRow 5).reflect.swap.n 0) :=
  (segment_leaf six5_2_1_0_0)

private theorem six5_2_1_1_full : Segment (atRow 5).reflect.swap 1 1 0 (keys (atRow 5).reflect.swap.n 1) :=
  (segment_leaf six5_2_1_1_0)

private theorem six5_2_1_2_full : Segment (atRow 5).reflect.swap 1 2 0 (keys (atRow 5).reflect.swap.n 2) :=
  (segment_union (segment_leaf six5_2_1_2_0) (segment_leaf six5_2_1_2_450))

private theorem six5_2_1_ready : Works (atRow 5).reflect.swap 1 :=
  works_two (by decide +kernel) six5_2_1_0_full six5_2_1_1_full six5_2_1_2_full

private theorem six5_3_0_0_full : Segment (atRow 5).reflect.turn 0 0 0 (keys (atRow 5).reflect.turn.n 0) :=
  (segment_leaf six5_3_0_0_0)

private theorem six5_3_0_1_full : Segment (atRow 5).reflect.turn 0 1 0 (keys (atRow 5).reflect.turn.n 1) :=
  (segment_leaf six5_3_0_1_0)

private theorem six5_3_0_2_full : Segment (atRow 5).reflect.turn 0 2 0 (keys (atRow 5).reflect.turn.n 2) :=
  (segment_union (segment_leaf six5_3_0_2_0) (segment_leaf six5_3_0_2_450))

private theorem six5_3_0_3_full : Segment (atRow 5).reflect.turn 0 3 0 (keys (atRow 5).reflect.turn.n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six5_3_0_3_0) (segment_leaf six5_3_0_3_90)) (segment_union (segment_leaf six5_3_0_3_180) (segment_union (segment_leaf six5_3_0_3_270) (segment_leaf six5_3_0_3_360)))) (segment_union (segment_union (segment_leaf six5_3_0_3_450) (segment_leaf six5_3_0_3_540)) (segment_union (segment_leaf six5_3_0_3_630) (segment_union (segment_leaf six5_3_0_3_720) (segment_leaf six5_3_0_3_810)))))

private theorem six5_3_0_ready : Works (atRow 5).reflect.turn 0 :=
  works_three (by decide +kernel) six5_3_0_0_full six5_3_0_1_full six5_3_0_2_full six5_3_0_3_full

private theorem six5_3_1_0_full : Segment (atRow 5).reflect.turn.swap 1 0 0 (keys (atRow 5).reflect.turn.swap.n 0) :=
  (segment_leaf six5_3_1_0_0)

private theorem six5_3_1_1_full : Segment (atRow 5).reflect.turn.swap 1 1 0 (keys (atRow 5).reflect.turn.swap.n 1) :=
  (segment_leaf six5_3_1_1_0)

private theorem six5_3_1_2_full : Segment (atRow 5).reflect.turn.swap 1 2 0 (keys (atRow 5).reflect.turn.swap.n 2) :=
  (segment_union (segment_leaf six5_3_1_2_0) (segment_leaf six5_3_1_2_450))

private theorem six5_3_1_ready : Works (atRow 5).reflect.turn.swap 1 :=
  works_two (by decide +kernel) six5_3_1_0_full six5_3_1_1_full six5_3_1_2_full

theorem full5 : Complete (atRow 5) :=
  ⟨six5_0_0_ready, six5_0_1_ready, six5_1_0_ready, six5_1_1_ready, six5_2_0_ready, six5_2_1_ready, six5_3_0_ready, six5_3_1_ready⟩

end Diffraction.Optics.Checks
