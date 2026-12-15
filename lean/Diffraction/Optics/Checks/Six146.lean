import Diffraction.Optics.Windows
import Diffraction.Optics.Checks.Six146Block000
import Diffraction.Optics.Checks.Six146Block001
import Diffraction.Optics.Checks.Six146Block002
import Diffraction.Optics.Checks.Six146Block003
import Diffraction.Optics.Checks.Six146Block004
import Diffraction.Optics.Checks.Six146Block005
import Diffraction.Optics.Checks.Six146Block006
import Diffraction.Optics.Checks.Six146Block007
import Diffraction.Optics.Checks.Six146Block008
import Diffraction.Optics.Checks.Six146Block009
import Diffraction.Optics.Checks.Six146Block010
import Diffraction.Optics.Checks.Six146Block011
import Diffraction.Optics.Checks.Six146Block012
import Diffraction.Optics.Checks.Six146Block013
import Diffraction.Optics.Checks.Six146Block014
import Diffraction.Optics.Checks.Six146Block015
import Diffraction.Optics.Checks.Six146Block016
import Diffraction.Optics.Checks.Six146Block017
import Diffraction.Optics.Checks.Six146Block018
import Diffraction.Optics.Checks.Six146Block019
import Diffraction.Optics.Checks.Six146Block020
import Diffraction.Optics.Checks.Six146Block021
import Diffraction.Optics.Checks.Six146Block022
import Diffraction.Optics.Checks.Six146Block023
import Diffraction.Optics.Checks.Six146Block024
import Diffraction.Optics.Checks.Six146Block025
import Diffraction.Optics.Checks.Six146Block026

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

private theorem six146_0_0_0_full : Segment (atRow 146) 0 0 0 (keys (atRow 146).n 0) :=
  (segment_leaf six146_0_0_0_0)

private theorem six146_0_0_1_full : Segment (atRow 146) 0 1 0 (keys (atRow 146).n 1) :=
  (segment_union (segment_leaf six146_0_0_1_0) (segment_union (segment_leaf six146_0_0_1_11) (segment_leaf six146_0_0_1_20)))

private theorem six146_0_0_2_full : Segment (atRow 146) 0 2 0 (keys (atRow 146).n 2) :=
  (segment_union (segment_union (segment_union (segment_union (segment_leaf six146_0_0_2_0) (segment_leaf six146_0_0_2_254)) (segment_union (segment_leaf six146_0_0_2_330) (segment_union (segment_leaf six146_0_0_2_401) (segment_leaf six146_0_0_2_471)))) (segment_union (segment_union (segment_leaf six146_0_0_2_515) (segment_union (segment_leaf six146_0_0_2_586) (segment_leaf six146_0_0_2_620))) (segment_union (segment_leaf six146_0_0_2_628) (segment_union (segment_leaf six146_0_0_2_684) (segment_leaf six146_0_0_2_722))))) (segment_union (segment_union (segment_union (segment_leaf six146_0_0_2_761) (segment_leaf six146_0_0_2_796)) (segment_union (segment_leaf six146_0_0_2_829) (segment_union (segment_leaf six146_0_0_2_839) (segment_leaf six146_0_0_2_867)))) (segment_union (segment_union (segment_leaf six146_0_0_2_905) (segment_union (segment_leaf six146_0_0_2_941) (segment_leaf six146_0_0_2_972))) (segment_union (segment_leaf six146_0_0_2_998) (segment_union (segment_leaf six146_0_0_2_1048) (segment_leaf six146_0_0_2_1199))))))

private theorem six146_0_0_3_full : Segment (atRow 146) 0 3 0 (keys (atRow 146).n 3) :=
  (segment_union (segment_union (segment_union (segment_union (segment_union (segment_union (segment_leaf six146_0_0_3_0) (segment_leaf six146_0_0_3_291)) (segment_union (segment_leaf six146_0_0_3_332) (segment_union (segment_leaf six146_0_0_3_400) (segment_leaf six146_0_0_3_405)))) (segment_union (segment_union (segment_leaf six146_0_0_3_440) (segment_union (segment_leaf six146_0_0_3_473) (segment_leaf six146_0_0_3_479))) (segment_union (segment_leaf six146_0_0_3_512) (segment_union (segment_leaf six146_0_0_3_517) (segment_leaf six146_0_0_3_549))))) (segment_union (segment_union (segment_union (segment_leaf six146_0_0_3_553) (segment_leaf six146_0_0_3_582)) (segment_union (segment_leaf six146_0_0_3_587) (segment_union (segment_leaf six146_0_0_3_590) (segment_leaf six146_0_0_3_618)))) (segment_union (segment_union (segment_leaf six146_0_0_3_623) (segment_union (segment_leaf six146_0_0_3_625) (segment_leaf six146_0_0_3_628))) (segment_union (segment_leaf six146_0_0_3_656) (segment_union (segment_leaf six146_0_0_3_661) (segment_leaf six146_0_0_3_664)))))) (segment_union (segment_union (segment_union (segment_union (segment_leaf six146_0_0_3_691) (segment_leaf six146_0_0_3_696)) (segment_union (segment_leaf six146_0_0_3_699) (segment_union (segment_leaf six146_0_0_3_701) (segment_leaf six146_0_0_3_726)))) (segment_union (segment_union (segment_leaf six146_0_0_3_731) (segment_union (segment_leaf six146_0_0_3_734) (segment_leaf six146_0_0_3_737))) (segment_union (segment_leaf six146_0_0_3_739) (segment_union (segment_leaf six146_0_0_3_764) (segment_leaf six146_0_0_3_768))))) (segment_union (segment_union (segment_union (segment_leaf six146_0_0_3_771) (segment_union (segment_leaf six146_0_0_3_773) (segment_leaf six146_0_0_3_775))) (segment_union (segment_leaf six146_0_0_3_796) (segment_union (segment_leaf six146_0_0_3_803) (segment_leaf six146_0_0_3_806)))) (segment_union (segment_union (segment_leaf six146_0_0_3_809) (segment_union (segment_leaf six146_0_0_3_812) (segment_leaf six146_0_0_3_833))) (segment_union (segment_leaf six146_0_0_3_838) (segment_union (segment_leaf six146_0_0_3_840) (segment_leaf six146_0_0_3_843))))))) (segment_union (segment_union (segment_union (segment_union (segment_union (segment_leaf six146_0_0_3_845) (segment_leaf six146_0_0_3_846)) (segment_union (segment_leaf six146_0_0_3_848) (segment_union (segment_leaf six146_0_0_3_849) (segment_leaf six146_0_0_3_850)))) (segment_union (segment_union (segment_leaf six146_0_0_3_871) (segment_union (segment_leaf six146_0_0_3_876) (segment_leaf six146_0_0_3_879))) (segment_union (segment_leaf six146_0_0_3_881) (segment_union (segment_leaf six146_0_0_3_883) (segment_leaf six146_0_0_3_885))))) (segment_union (segment_union (segment_union (segment_leaf six146_0_0_3_887) (segment_union (segment_leaf six146_0_0_3_907) (segment_leaf six146_0_0_3_912))) (segment_union (segment_leaf six146_0_0_3_915) (segment_union (segment_leaf six146_0_0_3_918) (segment_leaf six146_0_0_3_920)))) (segment_union (segment_union (segment_leaf six146_0_0_3_922) (segment_union (segment_leaf six146_0_0_3_924) (segment_leaf six146_0_0_3_944))) (segment_union (segment_leaf six146_0_0_3_949) (segment_union (segment_leaf six146_0_0_3_952) (segment_leaf six146_0_0_3_955)))))) (segment_union (segment_union (segment_union (segment_union (segment_leaf six146_0_0_3_958) (segment_leaf six146_0_0_3_960)) (segment_union (segment_leaf six146_0_0_3_976) (segment_union (segment_leaf six146_0_0_3_983) (segment_leaf six146_0_0_3_986)))) (segment_union (segment_union (segment_leaf six146_0_0_3_989) (segment_union (segment_leaf six146_0_0_3_991) (segment_leaf six146_0_0_3_993))) (segment_union (segment_leaf six146_0_0_3_995) (segment_union (segment_leaf six146_0_0_3_997) (segment_leaf six146_0_0_3_1012))))) (segment_union (segment_union (segment_union (segment_leaf six146_0_0_3_1021) (segment_union (segment_leaf six146_0_0_3_1025) (segment_leaf six146_0_0_3_1028))) (segment_union (segment_leaf six146_0_0_3_1031) (segment_union (segment_leaf six146_0_0_3_1033) (segment_leaf six146_0_0_3_1035)))) (segment_union (segment_union (segment_leaf six146_0_0_3_1056) (segment_union (segment_leaf six146_0_0_3_1063) (segment_leaf six146_0_0_3_1068))) (segment_union (segment_leaf six146_0_0_3_1071) (segment_union (segment_leaf six146_0_0_3_1127) (segment_leaf six146_0_0_3_1211))))))))

private theorem six146_0_0_ready : Works (atRow 146) 0 :=
  works_three (by decide +kernel) six146_0_0_0_full six146_0_0_1_full six146_0_0_2_full six146_0_0_3_full

private theorem six146_0_1_0_full : Segment (atRow 146).swap 1 0 0 (keys (atRow 146).swap.n 0) :=
  (segment_leaf six146_0_1_0_0)

private theorem six146_0_1_1_full : Segment (atRow 146).swap 1 1 0 (keys (atRow 146).swap.n 1) :=
  (segment_union (segment_leaf six146_0_1_1_0) (segment_leaf six146_0_1_1_34))

private theorem six146_0_1_2_full : Segment (atRow 146).swap 1 2 0 (keys (atRow 146).swap.n 2) :=
  (segment_union (segment_leaf six146_0_1_2_0) (segment_union (segment_leaf six146_0_1_2_702) (segment_leaf six146_0_1_2_1026)))

private theorem six146_0_1_ready : Works (atRow 146).swap 1 :=
  works_two (by decide +kernel) six146_0_1_0_full six146_0_1_1_full six146_0_1_2_full

private theorem six146_1_0_0_full : Segment (atRow 146).turn 0 0 0 (keys (atRow 146).turn.n 0) :=
  (segment_leaf six146_1_0_0_0)

private theorem six146_1_0_1_full : Segment (atRow 146).turn 0 1 0 (keys (atRow 146).turn.n 1) :=
  (segment_union (segment_leaf six146_1_0_1_0) (segment_leaf six146_1_0_1_33))

private theorem six146_1_0_2_full : Segment (atRow 146).turn 0 2 0 (keys (atRow 146).turn.n 2) :=
  (segment_union (segment_union (segment_union (segment_leaf six146_1_0_2_0) (segment_union (segment_leaf six146_1_0_2_363) (segment_leaf six146_1_0_2_541))) (segment_union (segment_leaf six146_1_0_2_660) (segment_union (segment_leaf six146_1_0_2_795) (segment_leaf six146_1_0_2_884)))) (segment_union (segment_union (segment_leaf six146_1_0_2_981) (segment_union (segment_leaf six146_1_0_2_1067) (segment_leaf six146_1_0_2_1117))) (segment_union (segment_union (segment_leaf six146_1_0_2_1136) (segment_leaf six146_1_0_2_1189)) (segment_union (segment_leaf six146_1_0_2_1206) (segment_leaf six146_1_0_2_1263)))))

private theorem six146_1_0_3_full : Segment (atRow 146).turn 0 3 0 (keys (atRow 146).turn.n 3) :=
  (segment_union (segment_union (segment_union (segment_union (segment_leaf six146_1_0_3_0) (segment_union (segment_leaf six146_1_0_3_404) (segment_leaf six146_1_0_3_548))) (segment_union (segment_union (segment_leaf six146_1_0_3_628) (segment_leaf six146_1_0_3_700)) (segment_union (segment_leaf six146_1_0_3_768) (segment_leaf six146_1_0_3_810)))) (segment_union (segment_union (segment_leaf six146_1_0_3_850) (segment_union (segment_leaf six146_1_0_3_887) (segment_leaf six146_1_0_3_939))) (segment_union (segment_union (segment_leaf six146_1_0_3_957) (segment_leaf six146_1_0_3_990)) (segment_union (segment_leaf six146_1_0_3_1023) (segment_leaf six146_1_0_3_1052))))) (segment_union (segment_union (segment_union (segment_leaf six146_1_0_3_1070) (segment_union (segment_leaf six146_1_0_3_1100) (segment_leaf six146_1_0_3_1120))) (segment_union (segment_union (segment_leaf six146_1_0_3_1130) (segment_leaf six146_1_0_3_1138)) (segment_union (segment_leaf six146_1_0_3_1145) (segment_leaf six146_1_0_3_1171)))) (segment_union (segment_union (segment_leaf six146_1_0_3_1182) (segment_union (segment_leaf six146_1_0_3_1198) (segment_leaf six146_1_0_3_1207))) (segment_union (segment_union (segment_leaf six146_1_0_3_1214) (segment_leaf six146_1_0_3_1219)) (segment_union (segment_leaf six146_1_0_3_1220) (segment_leaf six146_1_0_3_1256))))))

private theorem six146_1_0_ready : Works (atRow 146).turn 0 :=
  works_three (by decide +kernel) six146_1_0_0_full six146_1_0_1_full six146_1_0_2_full six146_1_0_3_full

private theorem six146_1_1_0_full : Segment (atRow 146).turn.swap 1 0 0 (keys (atRow 146).turn.swap.n 0) :=
  (segment_leaf six146_1_1_0_0)

private theorem six146_1_1_1_full : Segment (atRow 146).turn.swap 1 1 0 (keys (atRow 146).turn.swap.n 1) :=
  (segment_union (segment_leaf six146_1_1_1_0) (segment_leaf six146_1_1_1_31))

private theorem six146_1_1_2_full : Segment (atRow 146).turn.swap 1 2 0 (keys (atRow 146).turn.swap.n 2) :=
  (segment_union (segment_union (segment_leaf six146_1_1_2_0) (segment_leaf six146_1_1_2_829)) (segment_union (segment_leaf six146_1_1_2_1144) (segment_leaf six146_1_1_2_1291)))

private theorem six146_1_1_ready : Works (atRow 146).turn.swap 1 :=
  works_two (by decide +kernel) six146_1_1_0_full six146_1_1_1_full six146_1_1_2_full

private theorem six146_2_0_0_full : Segment (atRow 146).reflect 0 0 0 (keys (atRow 146).reflect.n 0) :=
  (segment_leaf six146_2_0_0_0)

private theorem six146_2_0_1_full : Segment (atRow 146).reflect 0 1 0 (keys (atRow 146).reflect.n 1) :=
  (segment_leaf six146_2_0_1_0)

private theorem six146_2_0_2_full : Segment (atRow 146).reflect 0 2 0 (keys (atRow 146).reflect.n 2) :=
  (segment_union (segment_leaf six146_2_0_2_0) (segment_leaf six146_2_0_2_648))

private theorem six146_2_0_3_full : Segment (atRow 146).reflect 0 3 0 (keys (atRow 146).reflect.n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six146_2_0_3_0) (segment_union (segment_leaf six146_2_0_3_108) (segment_leaf six146_2_0_3_216))) (segment_union (segment_leaf six146_2_0_3_324) (segment_union (segment_leaf six146_2_0_3_432) (segment_leaf six146_2_0_3_540)))) (segment_union (segment_union (segment_leaf six146_2_0_3_648) (segment_union (segment_leaf six146_2_0_3_756) (segment_leaf six146_2_0_3_864))) (segment_union (segment_leaf six146_2_0_3_972) (segment_union (segment_leaf six146_2_0_3_1080) (segment_leaf six146_2_0_3_1188)))))

private theorem six146_2_0_ready : Works (atRow 146).reflect 0 :=
  works_three (by decide +kernel) six146_2_0_0_full six146_2_0_1_full six146_2_0_2_full six146_2_0_3_full

private theorem six146_2_1_0_full : Segment (atRow 146).reflect.swap 1 0 0 (keys (atRow 146).reflect.swap.n 0) :=
  (segment_leaf six146_2_1_0_0)

private theorem six146_2_1_1_full : Segment (atRow 146).reflect.swap 1 1 0 (keys (atRow 146).reflect.swap.n 1) :=
  (segment_leaf six146_2_1_1_0)

private theorem six146_2_1_2_full : Segment (atRow 146).reflect.swap 1 2 0 (keys (atRow 146).reflect.swap.n 2) :=
  (segment_union (segment_leaf six146_2_1_2_0) (segment_leaf six146_2_1_2_648))

private theorem six146_2_1_ready : Works (atRow 146).reflect.swap 1 :=
  works_two (by decide +kernel) six146_2_1_0_full six146_2_1_1_full six146_2_1_2_full

private theorem six146_3_0_0_full : Segment (atRow 146).reflect.turn 0 0 0 (keys (atRow 146).reflect.turn.n 0) :=
  (segment_leaf six146_3_0_0_0)

private theorem six146_3_0_1_full : Segment (atRow 146).reflect.turn 0 1 0 (keys (atRow 146).reflect.turn.n 1) :=
  (segment_leaf six146_3_0_1_0)

private theorem six146_3_0_2_full : Segment (atRow 146).reflect.turn 0 2 0 (keys (atRow 146).reflect.turn.n 2) :=
  (segment_union (segment_leaf six146_3_0_2_0) (segment_leaf six146_3_0_2_648))

private theorem six146_3_0_3_full : Segment (atRow 146).reflect.turn 0 3 0 (keys (atRow 146).reflect.turn.n 3) :=
  (segment_union (segment_union (segment_union (segment_leaf six146_3_0_3_0) (segment_union (segment_leaf six146_3_0_3_108) (segment_leaf six146_3_0_3_216))) (segment_union (segment_leaf six146_3_0_3_324) (segment_union (segment_leaf six146_3_0_3_432) (segment_leaf six146_3_0_3_540)))) (segment_union (segment_union (segment_leaf six146_3_0_3_648) (segment_union (segment_leaf six146_3_0_3_756) (segment_leaf six146_3_0_3_864))) (segment_union (segment_leaf six146_3_0_3_972) (segment_union (segment_leaf six146_3_0_3_1080) (segment_leaf six146_3_0_3_1188)))))

private theorem six146_3_0_ready : Works (atRow 146).reflect.turn 0 :=
  works_three (by decide +kernel) six146_3_0_0_full six146_3_0_1_full six146_3_0_2_full six146_3_0_3_full

private theorem six146_3_1_0_full : Segment (atRow 146).reflect.turn.swap 1 0 0 (keys (atRow 146).reflect.turn.swap.n 0) :=
  (segment_leaf six146_3_1_0_0)

private theorem six146_3_1_1_full : Segment (atRow 146).reflect.turn.swap 1 1 0 (keys (atRow 146).reflect.turn.swap.n 1) :=
  (segment_leaf six146_3_1_1_0)

private theorem six146_3_1_2_full : Segment (atRow 146).reflect.turn.swap 1 2 0 (keys (atRow 146).reflect.turn.swap.n 2) :=
  (segment_union (segment_leaf six146_3_1_2_0) (segment_leaf six146_3_1_2_648))

private theorem six146_3_1_ready : Works (atRow 146).reflect.turn.swap 1 :=
  works_two (by decide +kernel) six146_3_1_0_full six146_3_1_1_full six146_3_1_2_full

theorem full146 : Complete (atRow 146) :=
  ⟨six146_0_0_ready, six146_0_1_ready, six146_1_0_ready, six146_1_1_ready, six146_2_0_ready, six146_2_1_ready, six146_3_0_ready, six146_3_1_ready⟩

end Diffraction.Optics.Checks
