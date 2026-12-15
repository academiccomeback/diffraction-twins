import Diffraction.Optics.Windows
import Diffraction.Optics.Checks.Six97Block000
import Diffraction.Optics.Checks.Six97Block001
import Diffraction.Optics.Checks.Six97Block002
import Diffraction.Optics.Checks.Six97Block003
import Diffraction.Optics.Checks.Six97Block004
import Diffraction.Optics.Checks.Six97Block005
import Diffraction.Optics.Checks.Six97Block006
import Diffraction.Optics.Checks.Six97Block007
import Diffraction.Optics.Checks.Six97Block008
import Diffraction.Optics.Checks.Six97Block009
import Diffraction.Optics.Checks.Six97Block010
import Diffraction.Optics.Checks.Six97Block011
import Diffraction.Optics.Checks.Six97Block012
import Diffraction.Optics.Checks.Six97Block013
import Diffraction.Optics.Checks.Six97Block014
import Diffraction.Optics.Checks.Six97Block015
import Diffraction.Optics.Checks.Six97Block016
import Diffraction.Optics.Checks.Six97Block017

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

private theorem six97_0_0_0_full : Segment (atRow 97) 0 0 0 (keys (atRow 97).n 0) :=
  (segment (by decide +kernel) (slab_union (slab_union (slab_union (slab_union (slab_union (slab_leaf six97_0_0_0_0_0) (slab_leaf six97_0_0_0_0_1)) (slab_union (slab_leaf six97_0_0_0_0_2) (slab_leaf six97_0_0_0_0_3))) (slab_union (slab_union (slab_leaf six97_0_0_0_0_4) (slab_leaf six97_0_0_0_0_5)) (slab_union (slab_leaf six97_0_0_0_0_6) (slab_leaf six97_0_0_0_0_7)))) (slab_union (slab_union (slab_union (slab_leaf six97_0_0_0_0_8) (slab_leaf six97_0_0_0_0_9)) (slab_union (slab_leaf six97_0_0_0_0_10) (slab_leaf six97_0_0_0_0_11))) (slab_union (slab_union (slab_leaf six97_0_0_0_0_12) (slab_leaf six97_0_0_0_0_13)) (slab_union (slab_leaf six97_0_0_0_0_14) (slab_leaf six97_0_0_0_0_15))))) (slab_union (slab_union (slab_union (slab_union (slab_leaf six97_0_0_0_0_16) (slab_leaf six97_0_0_0_0_17)) (slab_union (slab_leaf six97_0_0_0_0_18) (slab_leaf six97_0_0_0_0_19))) (slab_union (slab_union (slab_leaf six97_0_0_0_0_20) (slab_leaf six97_0_0_0_0_21)) (slab_union (slab_leaf six97_0_0_0_0_22) (slab_leaf six97_0_0_0_0_23)))) (slab_union (slab_union (slab_union (slab_leaf six97_0_0_0_0_24) (slab_leaf six97_0_0_0_0_25)) (slab_union (slab_leaf six97_0_0_0_0_26) (slab_leaf six97_0_0_0_0_27))) (slab_union (slab_union (slab_leaf six97_0_0_0_0_28) (slab_leaf six97_0_0_0_0_29)) (slab_union (slab_leaf six97_0_0_0_0_30) (slab_leaf six97_0_0_0_0_31)))))))

private theorem six97_0_0_1_full : Segment (atRow 97) 0 1 0 (keys (atRow 97).n 1) :=
  (segment_leaf six97_0_0_1_0)

private theorem six97_0_0_2_full : Segment (atRow 97) 0 2 0 (keys (atRow 97).n 2) :=
  (segment_union (segment_leaf six97_0_0_2_0) (segment_leaf six97_0_0_2_648))

private theorem six97_0_0_3_full : Segment (atRow 97) 0 3 0 (keys (atRow 97).n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six97_0_0_3_0) (segment_union (segment_leaf six97_0_0_3_108) (segment_leaf six97_0_0_3_216))) (segment_union (segment_leaf six97_0_0_3_324) (segment_union (segment_leaf six97_0_0_3_432) (segment_leaf six97_0_0_3_540)))) (segment_union (segment_union (segment_leaf six97_0_0_3_648) (segment_union (segment_leaf six97_0_0_3_756) (segment_leaf six97_0_0_3_864))) (segment_union (segment_leaf six97_0_0_3_972) (segment_union (segment_leaf six97_0_0_3_1080) (segment_leaf six97_0_0_3_1188)))))

private theorem six97_0_0_ready : Works (atRow 97) 0 :=
  works_three (by decide +kernel) six97_0_0_0_full six97_0_0_1_full six97_0_0_2_full six97_0_0_3_full

private theorem six97_0_1_0_full : Segment (atRow 97).swap 1 0 0 (keys (atRow 97).swap.n 0) :=
  (segment_leaf six97_0_1_0_0)

private theorem six97_0_1_1_full : Segment (atRow 97).swap 1 1 0 (keys (atRow 97).swap.n 1) :=
  (segment_leaf six97_0_1_1_0)

private theorem six97_0_1_2_full : Segment (atRow 97).swap 1 2 0 (keys (atRow 97).swap.n 2) :=
  (segment_union (segment_leaf six97_0_1_2_0) (segment_leaf six97_0_1_2_648))

private theorem six97_0_1_ready : Works (atRow 97).swap 1 :=
  works_two (by decide +kernel) six97_0_1_0_full six97_0_1_1_full six97_0_1_2_full

private theorem six97_1_0_0_full : Segment (atRow 97).turn 0 0 0 (keys (atRow 97).turn.n 0) :=
  (segment (by decide +kernel) (slab_union (slab_union (slab_union (slab_union (slab_union (slab_leaf six97_1_0_0_0_0) (slab_leaf six97_1_0_0_0_1)) (slab_union (slab_leaf six97_1_0_0_0_2) (slab_leaf six97_1_0_0_0_3))) (slab_union (slab_union (slab_leaf six97_1_0_0_0_4) (slab_leaf six97_1_0_0_0_5)) (slab_union (slab_leaf six97_1_0_0_0_6) (slab_leaf six97_1_0_0_0_7)))) (slab_union (slab_union (slab_union (slab_leaf six97_1_0_0_0_8) (slab_leaf six97_1_0_0_0_9)) (slab_union (slab_leaf six97_1_0_0_0_10) (slab_leaf six97_1_0_0_0_11))) (slab_union (slab_union (slab_leaf six97_1_0_0_0_12) (slab_leaf six97_1_0_0_0_13)) (slab_union (slab_leaf six97_1_0_0_0_14) (slab_leaf six97_1_0_0_0_15))))) (slab_union (slab_union (slab_union (slab_union (slab_leaf six97_1_0_0_0_16) (slab_leaf six97_1_0_0_0_17)) (slab_union (slab_leaf six97_1_0_0_0_18) (slab_leaf six97_1_0_0_0_19))) (slab_union (slab_union (slab_leaf six97_1_0_0_0_20) (slab_leaf six97_1_0_0_0_21)) (slab_union (slab_leaf six97_1_0_0_0_22) (slab_leaf six97_1_0_0_0_23)))) (slab_union (slab_union (slab_union (slab_leaf six97_1_0_0_0_24) (slab_leaf six97_1_0_0_0_25)) (slab_union (slab_leaf six97_1_0_0_0_26) (slab_leaf six97_1_0_0_0_27))) (slab_union (slab_union (slab_leaf six97_1_0_0_0_28) (slab_leaf six97_1_0_0_0_29)) (slab_union (slab_leaf six97_1_0_0_0_30) (slab_leaf six97_1_0_0_0_31)))))))

private theorem six97_1_0_1_full : Segment (atRow 97).turn 0 1 0 (keys (atRow 97).turn.n 1) :=
  (segment_leaf six97_1_0_1_0)

private theorem six97_1_0_2_full : Segment (atRow 97).turn 0 2 0 (keys (atRow 97).turn.n 2) :=
  (segment_union (segment_leaf six97_1_0_2_0) (segment_leaf six97_1_0_2_648))

private theorem six97_1_0_3_full : Segment (atRow 97).turn 0 3 0 (keys (atRow 97).turn.n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six97_1_0_3_0) (segment_union (segment_leaf six97_1_0_3_108) (segment_leaf six97_1_0_3_216))) (segment_union (segment_leaf six97_1_0_3_324) (segment_union (segment_leaf six97_1_0_3_432) (segment_leaf six97_1_0_3_540)))) (segment_union (segment_union (segment_leaf six97_1_0_3_648) (segment_union (segment_leaf six97_1_0_3_756) (segment_leaf six97_1_0_3_864))) (segment_union (segment_leaf six97_1_0_3_972) (segment_union (segment_leaf six97_1_0_3_1080) (segment_leaf six97_1_0_3_1188)))))

private theorem six97_1_0_ready : Works (atRow 97).turn 0 :=
  works_three (by decide +kernel) six97_1_0_0_full six97_1_0_1_full six97_1_0_2_full six97_1_0_3_full

private theorem six97_1_1_0_full : Segment (atRow 97).turn.swap 1 0 0 (keys (atRow 97).turn.swap.n 0) :=
  (segment_leaf six97_1_1_0_0)

private theorem six97_1_1_1_full : Segment (atRow 97).turn.swap 1 1 0 (keys (atRow 97).turn.swap.n 1) :=
  (segment_leaf six97_1_1_1_0)

private theorem six97_1_1_2_full : Segment (atRow 97).turn.swap 1 2 0 (keys (atRow 97).turn.swap.n 2) :=
  (segment_union (segment_leaf six97_1_1_2_0) (segment_leaf six97_1_1_2_648))

private theorem six97_1_1_ready : Works (atRow 97).turn.swap 1 :=
  works_two (by decide +kernel) six97_1_1_0_full six97_1_1_1_full six97_1_1_2_full

private theorem six97_2_0_0_full : Segment (atRow 97).reflect 0 0 0 (keys (atRow 97).reflect.n 0) :=
  (segment_leaf six97_2_0_0_0)

private theorem six97_2_0_1_full : Segment (atRow 97).reflect 0 1 0 (keys (atRow 97).reflect.n 1) :=
  (segment_leaf six97_2_0_1_0)

private theorem six97_2_0_2_full : Segment (atRow 97).reflect 0 2 0 (keys (atRow 97).reflect.n 2) :=
  (segment_union (segment_leaf six97_2_0_2_0) (segment_leaf six97_2_0_2_648))

private theorem six97_2_0_3_full : Segment (atRow 97).reflect 0 3 0 (keys (atRow 97).reflect.n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six97_2_0_3_0) (segment_union (segment_leaf six97_2_0_3_108) (segment_leaf six97_2_0_3_216))) (segment_union (segment_leaf six97_2_0_3_324) (segment_union (segment_leaf six97_2_0_3_432) (segment_leaf six97_2_0_3_540)))) (segment_union (segment_union (segment_leaf six97_2_0_3_648) (segment_union (segment_leaf six97_2_0_3_756) (segment_leaf six97_2_0_3_864))) (segment_union (segment_leaf six97_2_0_3_972) (segment_union (segment_leaf six97_2_0_3_1080) (segment_leaf six97_2_0_3_1188)))))

private theorem six97_2_0_ready : Works (atRow 97).reflect 0 :=
  works_three (by decide +kernel) six97_2_0_0_full six97_2_0_1_full six97_2_0_2_full six97_2_0_3_full

private theorem six97_2_1_0_full : Segment (atRow 97).reflect.swap 1 0 0 (keys (atRow 97).reflect.swap.n 0) :=
  (segment_leaf six97_2_1_0_0)

private theorem six97_2_1_1_full : Segment (atRow 97).reflect.swap 1 1 0 (keys (atRow 97).reflect.swap.n 1) :=
  (segment_leaf six97_2_1_1_0)

private theorem six97_2_1_2_full : Segment (atRow 97).reflect.swap 1 2 0 (keys (atRow 97).reflect.swap.n 2) :=
  (segment_union (segment_leaf six97_2_1_2_0) (segment_leaf six97_2_1_2_648))

private theorem six97_2_1_ready : Works (atRow 97).reflect.swap 1 :=
  works_two (by decide +kernel) six97_2_1_0_full six97_2_1_1_full six97_2_1_2_full

private theorem six97_3_0_0_full : Segment (atRow 97).reflect.turn 0 0 0 (keys (atRow 97).reflect.turn.n 0) :=
  (segment_leaf six97_3_0_0_0)

private theorem six97_3_0_1_full : Segment (atRow 97).reflect.turn 0 1 0 (keys (atRow 97).reflect.turn.n 1) :=
  (segment_leaf six97_3_0_1_0)

private theorem six97_3_0_2_full : Segment (atRow 97).reflect.turn 0 2 0 (keys (atRow 97).reflect.turn.n 2) :=
  (segment_union (segment_leaf six97_3_0_2_0) (segment_leaf six97_3_0_2_648))

private theorem six97_3_0_3_full : Segment (atRow 97).reflect.turn 0 3 0 (keys (atRow 97).reflect.turn.n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six97_3_0_3_0) (segment_union (segment_leaf six97_3_0_3_108) (segment_leaf six97_3_0_3_216))) (segment_union (segment_leaf six97_3_0_3_324) (segment_union (segment_leaf six97_3_0_3_432) (segment_leaf six97_3_0_3_540)))) (segment_union (segment_union (segment_leaf six97_3_0_3_648) (segment_union (segment_leaf six97_3_0_3_756) (segment_leaf six97_3_0_3_864))) (segment_union (segment_leaf six97_3_0_3_972) (segment_union (segment_leaf six97_3_0_3_1080) (segment_leaf six97_3_0_3_1188)))))

private theorem six97_3_0_ready : Works (atRow 97).reflect.turn 0 :=
  works_three (by decide +kernel) six97_3_0_0_full six97_3_0_1_full six97_3_0_2_full six97_3_0_3_full

private theorem six97_3_1_0_full : Segment (atRow 97).reflect.turn.swap 1 0 0 (keys (atRow 97).reflect.turn.swap.n 0) :=
  (segment_leaf six97_3_1_0_0)

private theorem six97_3_1_1_full : Segment (atRow 97).reflect.turn.swap 1 1 0 (keys (atRow 97).reflect.turn.swap.n 1) :=
  (segment_leaf six97_3_1_1_0)

private theorem six97_3_1_2_full : Segment (atRow 97).reflect.turn.swap 1 2 0 (keys (atRow 97).reflect.turn.swap.n 2) :=
  (segment_union (segment_leaf six97_3_1_2_0) (segment_leaf six97_3_1_2_648))

private theorem six97_3_1_ready : Works (atRow 97).reflect.turn.swap 1 :=
  works_two (by decide +kernel) six97_3_1_0_full six97_3_1_1_full six97_3_1_2_full

theorem full97 : Complete (atRow 97) :=
  ⟨six97_0_0_ready, six97_0_1_ready, six97_1_0_ready, six97_1_1_ready, six97_2_0_ready, six97_2_1_ready, six97_3_0_ready, six97_3_1_ready⟩

end Diffraction.Optics.Checks
