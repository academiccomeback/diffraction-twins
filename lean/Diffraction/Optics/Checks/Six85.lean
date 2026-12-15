import Diffraction.Optics.Windows
import Diffraction.Optics.Checks.Six85Block000
import Diffraction.Optics.Checks.Six85Block001
import Diffraction.Optics.Checks.Six85Block002
import Diffraction.Optics.Checks.Six85Block003
import Diffraction.Optics.Checks.Six85Block004
import Diffraction.Optics.Checks.Six85Block005
import Diffraction.Optics.Checks.Six85Block006
import Diffraction.Optics.Checks.Six85Block007
import Diffraction.Optics.Checks.Six85Block008
import Diffraction.Optics.Checks.Six85Block009
import Diffraction.Optics.Checks.Six85Block010
import Diffraction.Optics.Checks.Six85Block011
import Diffraction.Optics.Checks.Six85Block012
import Diffraction.Optics.Checks.Six85Block013
import Diffraction.Optics.Checks.Six85Block014
import Diffraction.Optics.Checks.Six85Block015
import Diffraction.Optics.Checks.Six85Block016
import Diffraction.Optics.Checks.Six85Block017
import Diffraction.Optics.Checks.Six85Block018
import Diffraction.Optics.Checks.Six85Block019
import Diffraction.Optics.Checks.Six85Block020
import Diffraction.Optics.Checks.Six85Block021
import Diffraction.Optics.Checks.Six85Block022
import Diffraction.Optics.Checks.Six85Block023
import Diffraction.Optics.Checks.Six85Block024
import Diffraction.Optics.Checks.Six85Block025

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

private theorem six85_0_0_0_full : Segment (atRow 85) 0 0 0 (keys (atRow 85).n 0) :=
  (segment (by decide +kernel) (slab_union (slab_union (slab_union (slab_union (slab_union (slab_union (slab_leaf six85_0_0_0_0_0) (slab_leaf six85_0_0_0_0_1)) (slab_union (slab_leaf six85_0_0_0_0_2) (slab_leaf six85_0_0_0_0_3))) (slab_union (slab_union (slab_leaf six85_0_0_0_0_4) (slab_leaf six85_0_0_0_0_5)) (slab_union (slab_leaf six85_0_0_0_0_6) (slab_leaf six85_0_0_0_0_7)))) (slab_union (slab_union (slab_union (slab_leaf six85_0_0_0_0_8) (slab_leaf six85_0_0_0_0_9)) (slab_union (slab_leaf six85_0_0_0_0_10) (slab_leaf six85_0_0_0_0_11))) (slab_union (slab_union (slab_leaf six85_0_0_0_0_12) (slab_leaf six85_0_0_0_0_13)) (slab_union (slab_leaf six85_0_0_0_0_14) (slab_leaf six85_0_0_0_0_15))))) (slab_union (slab_union (slab_union (slab_union (slab_leaf six85_0_0_0_0_16) (slab_leaf six85_0_0_0_0_17)) (slab_union (slab_leaf six85_0_0_0_0_18) (slab_leaf six85_0_0_0_0_19))) (slab_union (slab_union (slab_leaf six85_0_0_0_0_20) (slab_leaf six85_0_0_0_0_21)) (slab_union (slab_leaf six85_0_0_0_0_22) (slab_leaf six85_0_0_0_0_23)))) (slab_union (slab_union (slab_union (slab_leaf six85_0_0_0_0_24) (slab_leaf six85_0_0_0_0_25)) (slab_union (slab_leaf six85_0_0_0_0_26) (slab_leaf six85_0_0_0_0_27))) (slab_union (slab_union (slab_leaf six85_0_0_0_0_28) (slab_leaf six85_0_0_0_0_29)) (slab_union (slab_leaf six85_0_0_0_0_30) (slab_leaf six85_0_0_0_0_31)))))) (slab_union (slab_union (slab_union (slab_union (slab_union (slab_leaf six85_0_0_0_0_32) (slab_leaf six85_0_0_0_0_33)) (slab_union (slab_leaf six85_0_0_0_0_34) (slab_leaf six85_0_0_0_0_35))) (slab_union (slab_union (slab_leaf six85_0_0_0_0_36) (slab_leaf six85_0_0_0_0_37)) (slab_union (slab_leaf six85_0_0_0_0_38) (slab_leaf six85_0_0_0_0_39)))) (slab_union (slab_union (slab_union (slab_leaf six85_0_0_0_0_40) (slab_leaf six85_0_0_0_0_41)) (slab_union (slab_leaf six85_0_0_0_0_42) (slab_leaf six85_0_0_0_0_43))) (slab_union (slab_union (slab_leaf six85_0_0_0_0_44) (slab_leaf six85_0_0_0_0_45)) (slab_union (slab_leaf six85_0_0_0_0_46) (slab_leaf six85_0_0_0_0_47))))) (slab_union (slab_union (slab_union (slab_union (slab_leaf six85_0_0_0_0_48) (slab_leaf six85_0_0_0_0_49)) (slab_union (slab_leaf six85_0_0_0_0_50) (slab_leaf six85_0_0_0_0_51))) (slab_union (slab_union (slab_leaf six85_0_0_0_0_52) (slab_leaf six85_0_0_0_0_53)) (slab_union (slab_leaf six85_0_0_0_0_54) (slab_leaf six85_0_0_0_0_55)))) (slab_union (slab_union (slab_union (slab_leaf six85_0_0_0_0_56) (slab_leaf six85_0_0_0_0_57)) (slab_union (slab_leaf six85_0_0_0_0_58) (slab_leaf six85_0_0_0_0_59))) (slab_union (slab_union (slab_leaf six85_0_0_0_0_60) (slab_leaf six85_0_0_0_0_61)) (slab_union (slab_leaf six85_0_0_0_0_62) (slab_leaf six85_0_0_0_0_63))))))))

private theorem six85_0_0_1_full : Segment (atRow 85) 0 1 0 (keys (atRow 85).n 1) :=
  (segment_leaf six85_0_0_1_0)

private theorem six85_0_0_2_full : Segment (atRow 85) 0 2 0 (keys (atRow 85).n 2) :=
  (segment_union (segment_leaf six85_0_0_2_0) (segment_leaf six85_0_0_2_648))

private theorem six85_0_0_3_full : Segment (atRow 85) 0 3 0 (keys (atRow 85).n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six85_0_0_3_0) (segment_union (segment_leaf six85_0_0_3_108) (segment_leaf six85_0_0_3_216))) (segment_union (segment_leaf six85_0_0_3_324) (segment_union (segment_leaf six85_0_0_3_432) (segment_leaf six85_0_0_3_540)))) (segment_union (segment_union (segment_leaf six85_0_0_3_648) (segment_union (segment_leaf six85_0_0_3_756) (segment_leaf six85_0_0_3_864))) (segment_union (segment_leaf six85_0_0_3_972) (segment_union (segment_leaf six85_0_0_3_1080) (segment_leaf six85_0_0_3_1188)))))

private theorem six85_0_0_ready : Works (atRow 85) 0 :=
  works_three (by decide +kernel) six85_0_0_0_full six85_0_0_1_full six85_0_0_2_full six85_0_0_3_full

private theorem six85_0_1_0_full : Segment (atRow 85).swap 1 0 0 (keys (atRow 85).swap.n 0) :=
  (segment_leaf six85_0_1_0_0)

private theorem six85_0_1_1_full : Segment (atRow 85).swap 1 1 0 (keys (atRow 85).swap.n 1) :=
  (segment_leaf six85_0_1_1_0)

private theorem six85_0_1_2_full : Segment (atRow 85).swap 1 2 0 (keys (atRow 85).swap.n 2) :=
  (segment_union (segment_leaf six85_0_1_2_0) (segment_leaf six85_0_1_2_648))

private theorem six85_0_1_ready : Works (atRow 85).swap 1 :=
  works_two (by decide +kernel) six85_0_1_0_full six85_0_1_1_full six85_0_1_2_full

private theorem six85_1_0_0_full : Segment (atRow 85).turn 0 0 0 (keys (atRow 85).turn.n 0) :=
  (segment (by decide +kernel) (slab_union (slab_union (slab_union (slab_union (slab_union (slab_union (slab_leaf six85_1_0_0_0_0) (slab_leaf six85_1_0_0_0_1)) (slab_union (slab_leaf six85_1_0_0_0_2) (slab_leaf six85_1_0_0_0_3))) (slab_union (slab_union (slab_leaf six85_1_0_0_0_4) (slab_leaf six85_1_0_0_0_5)) (slab_union (slab_leaf six85_1_0_0_0_6) (slab_leaf six85_1_0_0_0_7)))) (slab_union (slab_union (slab_union (slab_leaf six85_1_0_0_0_8) (slab_leaf six85_1_0_0_0_9)) (slab_union (slab_leaf six85_1_0_0_0_10) (slab_leaf six85_1_0_0_0_11))) (slab_union (slab_union (slab_leaf six85_1_0_0_0_12) (slab_leaf six85_1_0_0_0_13)) (slab_union (slab_leaf six85_1_0_0_0_14) (slab_leaf six85_1_0_0_0_15))))) (slab_union (slab_union (slab_union (slab_union (slab_leaf six85_1_0_0_0_16) (slab_leaf six85_1_0_0_0_17)) (slab_union (slab_leaf six85_1_0_0_0_18) (slab_leaf six85_1_0_0_0_19))) (slab_union (slab_union (slab_leaf six85_1_0_0_0_20) (slab_leaf six85_1_0_0_0_21)) (slab_union (slab_leaf six85_1_0_0_0_22) (slab_leaf six85_1_0_0_0_23)))) (slab_union (slab_union (slab_union (slab_leaf six85_1_0_0_0_24) (slab_leaf six85_1_0_0_0_25)) (slab_union (slab_leaf six85_1_0_0_0_26) (slab_leaf six85_1_0_0_0_27))) (slab_union (slab_union (slab_leaf six85_1_0_0_0_28) (slab_leaf six85_1_0_0_0_29)) (slab_union (slab_leaf six85_1_0_0_0_30) (slab_leaf six85_1_0_0_0_31)))))) (slab_union (slab_union (slab_union (slab_union (slab_union (slab_leaf six85_1_0_0_0_32) (slab_leaf six85_1_0_0_0_33)) (slab_union (slab_leaf six85_1_0_0_0_34) (slab_leaf six85_1_0_0_0_35))) (slab_union (slab_union (slab_leaf six85_1_0_0_0_36) (slab_leaf six85_1_0_0_0_37)) (slab_union (slab_leaf six85_1_0_0_0_38) (slab_leaf six85_1_0_0_0_39)))) (slab_union (slab_union (slab_union (slab_leaf six85_1_0_0_0_40) (slab_leaf six85_1_0_0_0_41)) (slab_union (slab_leaf six85_1_0_0_0_42) (slab_leaf six85_1_0_0_0_43))) (slab_union (slab_union (slab_leaf six85_1_0_0_0_44) (slab_leaf six85_1_0_0_0_45)) (slab_union (slab_leaf six85_1_0_0_0_46) (slab_leaf six85_1_0_0_0_47))))) (slab_union (slab_union (slab_union (slab_union (slab_leaf six85_1_0_0_0_48) (slab_leaf six85_1_0_0_0_49)) (slab_union (slab_leaf six85_1_0_0_0_50) (slab_leaf six85_1_0_0_0_51))) (slab_union (slab_union (slab_leaf six85_1_0_0_0_52) (slab_leaf six85_1_0_0_0_53)) (slab_union (slab_leaf six85_1_0_0_0_54) (slab_leaf six85_1_0_0_0_55)))) (slab_union (slab_union (slab_union (slab_leaf six85_1_0_0_0_56) (slab_leaf six85_1_0_0_0_57)) (slab_union (slab_leaf six85_1_0_0_0_58) (slab_leaf six85_1_0_0_0_59))) (slab_union (slab_union (slab_leaf six85_1_0_0_0_60) (slab_leaf six85_1_0_0_0_61)) (slab_union (slab_leaf six85_1_0_0_0_62) (slab_leaf six85_1_0_0_0_63))))))))

private theorem six85_1_0_1_full : Segment (atRow 85).turn 0 1 0 (keys (atRow 85).turn.n 1) :=
  (segment_leaf six85_1_0_1_0)

private theorem six85_1_0_2_full : Segment (atRow 85).turn 0 2 0 (keys (atRow 85).turn.n 2) :=
  (segment_union (segment_leaf six85_1_0_2_0) (segment_leaf six85_1_0_2_648))

private theorem six85_1_0_3_full : Segment (atRow 85).turn 0 3 0 (keys (atRow 85).turn.n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six85_1_0_3_0) (segment_union (segment_leaf six85_1_0_3_108) (segment_leaf six85_1_0_3_216))) (segment_union (segment_leaf six85_1_0_3_324) (segment_union (segment_leaf six85_1_0_3_432) (segment_leaf six85_1_0_3_540)))) (segment_union (segment_union (segment_leaf six85_1_0_3_648) (segment_union (segment_leaf six85_1_0_3_756) (segment_leaf six85_1_0_3_864))) (segment_union (segment_leaf six85_1_0_3_972) (segment_union (segment_leaf six85_1_0_3_1080) (segment_leaf six85_1_0_3_1188)))))

private theorem six85_1_0_ready : Works (atRow 85).turn 0 :=
  works_three (by decide +kernel) six85_1_0_0_full six85_1_0_1_full six85_1_0_2_full six85_1_0_3_full

private theorem six85_1_1_0_full : Segment (atRow 85).turn.swap 1 0 0 (keys (atRow 85).turn.swap.n 0) :=
  (segment_leaf six85_1_1_0_0)

private theorem six85_1_1_1_full : Segment (atRow 85).turn.swap 1 1 0 (keys (atRow 85).turn.swap.n 1) :=
  (segment_leaf six85_1_1_1_0)

private theorem six85_1_1_2_full : Segment (atRow 85).turn.swap 1 2 0 (keys (atRow 85).turn.swap.n 2) :=
  (segment_union (segment_leaf six85_1_1_2_0) (segment_leaf six85_1_1_2_648))

private theorem six85_1_1_ready : Works (atRow 85).turn.swap 1 :=
  works_two (by decide +kernel) six85_1_1_0_full six85_1_1_1_full six85_1_1_2_full

private theorem six85_2_0_0_full : Segment (atRow 85).reflect 0 0 0 (keys (atRow 85).reflect.n 0) :=
  (segment_leaf six85_2_0_0_0)

private theorem six85_2_0_1_full : Segment (atRow 85).reflect 0 1 0 (keys (atRow 85).reflect.n 1) :=
  (segment_leaf six85_2_0_1_0)

private theorem six85_2_0_2_full : Segment (atRow 85).reflect 0 2 0 (keys (atRow 85).reflect.n 2) :=
  (segment_union (segment_leaf six85_2_0_2_0) (segment_leaf six85_2_0_2_648))

private theorem six85_2_0_3_full : Segment (atRow 85).reflect 0 3 0 (keys (atRow 85).reflect.n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six85_2_0_3_0) (segment_union (segment_leaf six85_2_0_3_108) (segment_leaf six85_2_0_3_216))) (segment_union (segment_leaf six85_2_0_3_324) (segment_union (segment_leaf six85_2_0_3_432) (segment_leaf six85_2_0_3_540)))) (segment_union (segment_union (segment_leaf six85_2_0_3_648) (segment_union (segment_leaf six85_2_0_3_756) (segment_leaf six85_2_0_3_864))) (segment_union (segment_leaf six85_2_0_3_972) (segment_union (segment_leaf six85_2_0_3_1080) (segment_leaf six85_2_0_3_1188)))))

private theorem six85_2_0_ready : Works (atRow 85).reflect 0 :=
  works_three (by decide +kernel) six85_2_0_0_full six85_2_0_1_full six85_2_0_2_full six85_2_0_3_full

private theorem six85_2_1_0_full : Segment (atRow 85).reflect.swap 1 0 0 (keys (atRow 85).reflect.swap.n 0) :=
  (segment_leaf six85_2_1_0_0)

private theorem six85_2_1_1_full : Segment (atRow 85).reflect.swap 1 1 0 (keys (atRow 85).reflect.swap.n 1) :=
  (segment_leaf six85_2_1_1_0)

private theorem six85_2_1_2_full : Segment (atRow 85).reflect.swap 1 2 0 (keys (atRow 85).reflect.swap.n 2) :=
  (segment_union (segment_leaf six85_2_1_2_0) (segment_leaf six85_2_1_2_648))

private theorem six85_2_1_ready : Works (atRow 85).reflect.swap 1 :=
  works_two (by decide +kernel) six85_2_1_0_full six85_2_1_1_full six85_2_1_2_full

private theorem six85_3_0_0_full : Segment (atRow 85).reflect.turn 0 0 0 (keys (atRow 85).reflect.turn.n 0) :=
  (segment_leaf six85_3_0_0_0)

private theorem six85_3_0_1_full : Segment (atRow 85).reflect.turn 0 1 0 (keys (atRow 85).reflect.turn.n 1) :=
  (segment_leaf six85_3_0_1_0)

private theorem six85_3_0_2_full : Segment (atRow 85).reflect.turn 0 2 0 (keys (atRow 85).reflect.turn.n 2) :=
  (segment_union (segment_leaf six85_3_0_2_0) (segment_leaf six85_3_0_2_648))

private theorem six85_3_0_3_full : Segment (atRow 85).reflect.turn 0 3 0 (keys (atRow 85).reflect.turn.n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six85_3_0_3_0) (segment_union (segment_leaf six85_3_0_3_108) (segment_leaf six85_3_0_3_216))) (segment_union (segment_leaf six85_3_0_3_324) (segment_union (segment_leaf six85_3_0_3_432) (segment_leaf six85_3_0_3_540)))) (segment_union (segment_union (segment_leaf six85_3_0_3_648) (segment_union (segment_leaf six85_3_0_3_756) (segment_leaf six85_3_0_3_864))) (segment_union (segment_leaf six85_3_0_3_972) (segment_union (segment_leaf six85_3_0_3_1080) (segment_leaf six85_3_0_3_1188)))))

private theorem six85_3_0_ready : Works (atRow 85).reflect.turn 0 :=
  works_three (by decide +kernel) six85_3_0_0_full six85_3_0_1_full six85_3_0_2_full six85_3_0_3_full

private theorem six85_3_1_0_full : Segment (atRow 85).reflect.turn.swap 1 0 0 (keys (atRow 85).reflect.turn.swap.n 0) :=
  (segment_leaf six85_3_1_0_0)

private theorem six85_3_1_1_full : Segment (atRow 85).reflect.turn.swap 1 1 0 (keys (atRow 85).reflect.turn.swap.n 1) :=
  (segment_leaf six85_3_1_1_0)

private theorem six85_3_1_2_full : Segment (atRow 85).reflect.turn.swap 1 2 0 (keys (atRow 85).reflect.turn.swap.n 2) :=
  (segment_union (segment_leaf six85_3_1_2_0) (segment_leaf six85_3_1_2_648))

private theorem six85_3_1_ready : Works (atRow 85).reflect.turn.swap 1 :=
  works_two (by decide +kernel) six85_3_1_0_full six85_3_1_1_full six85_3_1_2_full

theorem full85 : Complete (atRow 85) :=
  ⟨six85_0_0_ready, six85_0_1_ready, six85_1_0_ready, six85_1_1_ready, six85_2_0_ready, six85_2_1_ready, six85_3_0_ready, six85_3_1_ready⟩

end Diffraction.Optics.Checks
