import Diffraction.Atlas.P25Jobs

/-! Schedules for the restricted return search. A step lists factor
coefficient indices, pruning flags, count precision and section lags.
Every schedule is checked in the kernel using the same soundness proof. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
namespace Diffraction.Atlas.P25
open Enumeration.Manifest
open Enumeration.Matrix (Plan)

private def order146_311 : Plan := ⟨[
  ⟨[4,48,7,12,15,28,32,36,40,5,6,49,13,14],7,2,[]⟩],[]⟩
theorem job146_311 : Job ex146 9 ⟨3,1,1⟩ :=
  root_branch (p := order146_311) (checked (by decide +kernel))

private def order146_312 : Plan := ⟨[
  ⟨[4,27,12,24,7,8,15,16,0,3,11,19,20,23],7,2,[]⟩,
  ⟨[9,10,28,25,17,18],7,2,[]⟩],[]⟩
theorem job146_312 : Job ex146 9 ⟨3,1,2⟩ :=
  root_branch (p := order146_312) (checked (by decide +kernel))

private def order146_321 : Plan := ⟨[
  ⟨[40,41,43,44,20,23,21,22,36,39,37,38,24,27,25,26],7,2,[9973,10044,9974,10116,9976,9972,10260,9975,10188]⟩,
  ⟨[32,35,33,34],7,2,[9541,9612,9684,9540,9542,9756,9543,9828]⟩,
  ⟨[28,31,29,30],7,2,[9180,9109,7956,7884,8532,8316]⟩,
  ⟨[0,3,1,2],7,2,[4752,4753,4754,4824,8964,4755,4896]⟩,
  ⟨[16,19,17,18],7,2,[2625,2766,2623,7345]⟩,
  ⟨[4,7,5,6],7,2,[4322,4392,4321,4320,2624,2622]⟩,
  ⟨[12,15,13,14],7,2,[6984,6913,6912,2618,6914]⟩,
  ⟨[8,11,9,10],7,2,[3890,3458,3889]⟩],[]⟩
theorem job146_321 : Job ex146 9 ⟨3,2,1⟩ :=
  root_branch (p := order146_321) (checked (by decide +kernel))

private def order146_322 : Plan := ⟨[
  ⟨[20,21,23,24,26,27,29,30,0,1,2,3,4],7,2,[]⟩,
  ⟨[5,6,7,8],7,2,[]⟩,
  ⟨[9,10,11,12,16],7,2,[]⟩,
  ⟨[13,14,15,17,18,19],7,2,[]⟩],[]⟩
theorem job146_322 : Job ex146 9 ⟨3,2,2⟩ :=
  root_branch (p := order146_322) (checked (by decide +kernel))

private def order146_331 : Plan := ⟨[
  ⟨[32,33,35,36,38,39,0,3,1,2,12,15,13,14,4,7,5],7,2,[]⟩,
  ⟨[6,8],7,2,[]⟩,
  ⟨[11,9],7,2,[7344,7345,7416,7632,7560,7488,7346]⟩,
  ⟨[10,16],7,2,[6050,5472,5328,5620,6768,6484,7056]⟩,
  ⟨[19,17],7,2,[6336,2626,5904,6984]⟩,
  ⟨[18,28],7,2,[2766,2625,2624,2838]⟩,
  ⟨[31,29],7,2,[9976]⟩,
  ⟨[30,20],7,2,[4753,10044,9973,9972,9974,4752,10260,10116,10188]⟩,
  ⟨[23,21],7,2,[4824,2620,9975]⟩,
  ⟨[22,24],7,2,[2617,2688,2616]⟩,
  ⟨[27,25],7,2,[2596,3028]⟩,
  ⟨[26],7,2,[7884,3890,3960]⟩],[]⟩
theorem job146_331 : Job ex146 9 ⟨3,3,1⟩ :=
  root_branch (p := order146_331) (checked (by decide +kernel))

private def order146_332 : Plan := ⟨[
  ⟨[16,17,19,20,22,23,25,26,28,29,31,32,0,3,1,2,12],7,2,[]⟩,
  ⟨[15,13],7,2,[]⟩,
  ⟨[14,4],7,2,[]⟩,
  ⟨[7,5],7,2,[]⟩,
  ⟨[6,8],7,2,[4753,2694,4824,4752,15156,12529]⟩,
  ⟨[11,9],7,2,[]⟩],[]⟩
theorem job146_332 : Job ex146 9 ⟨3,3,2⟩ :=
  root_branch (p := order146_332) (checked (by decide +kernel))

private def order146_341 : Plan := ⟨[
  ⟨[24,25,27,28,30,31,33,34,0,8,4,3,11,7,1,9,5],7,2,[]⟩,
  ⟨[2,10,6],7,2,[6052,5472,5256,6482,6336,5328,6916]⟩,
  ⟨[12,20,16],7,2,[6624]⟩,
  ⟨[15,23,19],7,2,[]⟩,
  ⟨[13,21,17],7,2,[3028,3460,2602,2596,2608,3892]⟩,
  ⟨[14,22,18],7,2,[3890,3960]⟩],[]⟩
theorem job146_341 : Job ex146 9 ⟨3,4,1⟩ :=
  root_branch (p := order146_341) (checked (by decide +kernel))

private def order146_342 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,6,7,8,9,10,11,33,24,30,27,12,21],7,2,[]⟩,
  ⟨[15,18,13],7,2,[]⟩,
  ⟨[22,16,19],7,2,[11236,12168,11160]⟩],[]⟩
theorem job146_342 : Job ex146 9 ⟨3,4,2⟩ :=
  root_branch (p := order146_342) (checked (by decide +kernel))

private def order146_351 : Plan := ⟨[
  ⟨[8,9,10,12,13,14,16,19,25,26,28,29,11,15,17,20],7,2,[9540,9541,9612]⟩,
  ⟨[22,23,0,4],7,2,[9972,8460]⟩,
  ⟨[1,2,3,5,6,7],7,2,[]⟩],[]⟩
theorem job146_351 : Job ex146 9 ⟨3,5,1⟩ :=
  root_branch (p := order146_351) (checked (by decide +kernel))

private def order146_352 : Plan := ⟨[
  ⟨[0,1,2,4,5,6,8,11,32,33,35,36,3,7,9,12],7,2,[4321,4320,4752,4392,4824,4753]⟩,
  ⟨[14,15,29,30],7,2,[3960,3891,3890,4032,4754]⟩,
  ⟨[17,18,20,21,23,26],7,2,[]⟩],[]⟩
theorem job146_352 : Job ex146 9 ⟨3,5,2⟩ :=
  root_branch (p := order146_352) (checked (by decide +kernel))

private def order146_361 : Plan := ⟨[
  ⟨[0,11,4,17,14,3,20,7,8,23,5,6,12,15,18],7,2,[]⟩,
  ⟨[1,2,21,9,24],7,2,[]⟩],[]⟩
theorem job146_361 : Job ex146 9 ⟨3,6,1⟩ :=
  root_branch (p := order146_361) (checked (by decide +kernel))

private def order146_362 : Plan := ⟨[
  ⟨[0,1,2,13,28,29,3,14,7,34,35,8,10,31,32,11],7,2,[]⟩,
  ⟨[16,17,25,26,4,37,38],7,2,[]⟩],[]⟩
theorem job146_362 : Job ex146 9 ⟨3,6,2⟩ :=
  root_branch (p := order146_362) (checked (by decide +kernel))

private def order146_411 : Plan := ⟨[
  ⟨[21,22,23,36,37,38,24,25,26,27,28,29,30,31,32],7,2,[8898,8826,9702,9774,9330,9258,9548,8970]⟩,
  ⟨[0,1,2,3,4,5],7,2,[]⟩],[]⟩
theorem job146_411 : Job ex146 9 ⟨4,1,1⟩ :=
  root_branch (p := order146_411) (checked (by decide +kernel))

private def order146_412 : Plan := ⟨[
  ⟨[3,4,5,19,20,22,18,6,7,8,23,24,9,10,11],7,2,[]⟩],[]⟩
theorem job146_412 : Job ex146 9 ⟨4,1,2⟩ :=
  root_branch (p := order146_412) (checked (by decide +kernel))

private def order146_421 : Plan := ⟨[
  ⟨[30,31,32,34,35,36,15,17,16,27,29,28,18,20,19,24],7,2,[10044,9974]⟩,
  ⟨[26,25,21,23],7,2,[9541,9542,9540,9612,9543,10116,10188,9756]⟩,
  ⟨[22,0,2,1],7,2,[4753,4752,9180,8388,9109,4756,4968,9324]⟩,
  ⟨[12,14,13,3],7,2,[2623,2624,2838,2766]⟩,
  ⟨[5,4,9,11],7,2,[4322,4392,4324,4536]⟩,
  ⟨[10,6,8,7],7,2,[]⟩],[]⟩
theorem job146_421 : Job ex146 9 ⟨4,2,1⟩ :=
  root_branch (p := order146_421) (checked (by decide +kernel))

private def order146_422 : Plan := ⟨[
  ⟨[15,16,17,19,20,21,23,24,25,27,28,29],7,2,[]⟩,
  ⟨[0,1,2],7,2,[]⟩,
  ⟨[3,4,5],7,2,[]⟩,
  ⟨[6,7,8],7,2,[]⟩,
  ⟨[9,10,11,12,13,14],7,2,[]⟩],[]⟩
theorem job146_422 : Job ex146 9 ⟨4,2,2⟩ :=
  root_branch (p := order146_422) (checked (by decide +kernel))

private def order146_431 : Plan := ⟨[
  ⟨[12,13,14,15,16,17,18,19,20,24,25,26,28,29,30,32,33,34],7,2,[]⟩,
  ⟨[21,22,23],7,2,[9612,9252,8820,8892,8316,9972]⟩,
  ⟨[0,1,2],7,2,[4753,4752,9180,7956,8245,4754,4824,8532]⟩,
  ⟨[3,4,5,6,7,8,9,10,11],7,2,[3890,4322]⟩],[]⟩
theorem job146_431 : Job ex146 9 ⟨4,3,1⟩ :=
  root_branch (p := order146_431) (checked (by decide +kernel))

private def order146_432 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,6,7,8,9,10,11,32,24,28,12,20,16],7,2,[]⟩,
  ⟨[14,22,18],7,2,[]⟩,
  ⟨[26,34,30],7,2,[]⟩,
  ⟨[13,21,17],7,2,[11236]⟩],[]⟩
theorem job146_432 : Job ex146 9 ⟨4,3,2⟩ :=
  root_branch (p := order146_432) (checked (by decide +kernel))

private def order146_441 : Plan := ⟨[
  ⟨[18,19,20,22,23,24,26,27,28,30,31,32,0,2,1,6,8,7],7,2,[]⟩,
  ⟨[3,5,4],7,2,[]⟩,
  ⟨[9,11,10],7,2,[6984,6912,5904]⟩,
  ⟨[15,17,16],7,2,[6624]⟩,
  ⟨[12,14,13],7,2,[3890,4322]⟩],[]⟩
theorem job146_441 : Job ex146 9 ⟨4,4,1⟩ :=
  root_branch (p := order146_441) (checked (by decide +kernel))

private def order146_442 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,6,7,8,9,21,13,17,37,25,33,29],7,2,[]⟩,
  ⟨[10,22,14],7,2,[]⟩,
  ⟨[18,11,23],7,2,[11160,10728,11669]⟩,
  ⟨[15,19,26],7,2,[11520,11808,11236,12099]⟩],[]⟩
theorem job146_442 : Job ex146 9 ⟨4,4,2⟩ :=
  root_branch (p := order146_442) (checked (by decide +kernel))

private def order146_451 : Plan := ⟨[
  ⟨[6,7,8,9,10,11,12,13,14,16,17,18,28,24],7,2,[]⟩,
  ⟨[20,0,3],7,2,[]⟩,
  ⟨[1,2,4,5],7,2,[]⟩,
  ⟨[21,22],7,2,[]⟩,
  ⟨[25,26,29,30],7,2,[3890,4322,3025,9112,4392]⟩],[]⟩
theorem job146_451 : Job ex146 9 ⟨4,5,1⟩ :=
  root_branch (p := order146_451) (checked (by decide +kernel))

private def order146_452 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,38,39,40,42,43,44,6,10],7,2,[]⟩,
  ⟨[7,8,11,12,34],7,2,[4322,4320,4392,4321,4753,4324,4896,4323,4464]⟩,
  ⟨[26,30,14,15,16],7,2,[4824,12024]⟩,
  ⟨[35,36,18,22],7,2,[3960,4032,3888,4104,11160,3891]⟩,
  ⟨[19,20,23,24],7,2,[]⟩],[]⟩
theorem job146_452 : Job ex146 9 ⟨4,5,2⟩ :=
  root_branch (p := order146_452) (checked (by decide +kernel))

private def order146_461 : Plan := ⟨[
  ⟨[0,18,3,10,14,2,22,5,6,26,4,19,20,1],7,2,[14277,14346,14490,14278]⟩,
  ⟨[11,12,15,16],7,2,[]⟩],[]⟩
theorem job146_461 : Job ex146 9 ⟨4,6,1⟩ :=
  root_branch (p := order146_461) (checked (by decide +kernel))

private def order146_462 : Plan := ⟨[
  ⟨[0,1,2,8,9,43,7,44,45,35,15,16,17,36,37,31],7,2,[]⟩,
  ⟨[39,3,11,12,13,40,41],7,2,[]⟩,
  ⟨[19,20,21,32,33,23,27],7,2,[]⟩],[]⟩
theorem job146_462 : Job ex146 9 ⟨4,6,2⟩ :=
  root_branch (p := order146_462) (checked (by decide +kernel))

private def order146_511 : Plan := ⟨[
  ⟨[2,3,24,27,14,15,25,26,16,17,18,19,20,21],7,2,[8218,8650,9402,9834,8502,8934]⟩,
  ⟨[0,1,4,5],7,2,[]⟩],[]⟩
theorem job146_511 : Job ex146 9 ⟨5,1,1⟩ :=
  root_branch (p := order146_511) (checked (by decide +kernel))

private def order146_512 : Plan := ⟨[
  ⟨[2,3,15,17,12,6,7,13,14,4,5,8,9,18,19,20],7,2,[]⟩],[]⟩
theorem job146_512 : Job ex146 9 ⟨5,1,2⟩ :=
  root_branch (p := order146_512) (checked (by decide +kernel))

private def order146_521 : Plan := ⟨[
  ⟨[0,1,2,3,20,21,25,26],7,2,[]⟩,
  ⟨[4,5,6,7,22,23,27,28],7,2,[]⟩,
  ⟨[8,9,10,11],7,2,[6051,6482,6768]⟩,
  ⟨[12,13,14,15],7,2,[2613,2754]⟩],[]⟩
theorem job146_521 : Job ex146 9 ⟨5,2,1⟩ :=
  root_branch (p := order146_521) (checked (by decide +kernel))

private def order146_522 : Plan := ⟨[
  ⟨[0,1,2,3,20,21,25,26,10,15,4,5,6,8],7,2,[]⟩,
  ⟨[7,9],7,2,[10805,11160,10728]⟩,
  ⟨[22,23,27,28],7,2,[]⟩],[]⟩
theorem job146_522 : Job ex146 9 ⟨5,2,2⟩ :=
  root_branch (p := order146_522) (checked (by decide +kernel))

private def order146_531 : Plan := ⟨[
  ⟨[8,9,10,11,12,13,16,17,21,22,26,27,14,15],7,2,[]⟩,
  ⟨[18,19,23,24,28,29],7,2,[8892,8679,9111,8820,8964,9541,7956]⟩,
  ⟨[0,1],7,2,[9612]⟩,
  ⟨[2,3,4,5,6,7],7,2,[3892]⟩],[]⟩
theorem job146_531 : Job ex146 9 ⟨5,3,1⟩ :=
  root_branch (p := order146_531) (checked (by decide +kernel))

private def order146_532 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,6,7,8,18,13,33,23,28,9,19,14],7,2,[10728,11160,10805,11592]⟩,
  ⟨[11,21,16],7,2,[10804,11088,10656,11236,11952,11520]⟩,
  ⟨[10,20,15],7,2,[]⟩],[]⟩
theorem job146_532 : Job ex146 9 ⟨5,3,2⟩ :=
  root_branch (p := order146_532) (checked (by decide +kernel))

private def order146_541 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,17,27,22,13],7,2,[]⟩,
  ⟨[28,18,23],7,2,[]⟩,
  ⟨[15,30,20],7,2,[4324,10260,9544]⟩,
  ⟨[25,14,29],7,2,[3460,3028,2608,4752,4753,2602,1152,10044]⟩,
  ⟨[19,24],7,2,[]⟩],[]⟩
theorem job146_541 : Job ex146 9 ⟨5,4,1⟩ :=
  root_branch (p := order146_541) (checked (by decide +kernel))

private def order146_542 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,6,21,11,16,41,26,36,31,7,22,12],7,2,[10805,11237,10728]⟩,
  ⟨[17,9,24],7,2,[11160,11669]⟩,
  ⟨[14,19,8],7,2,[10656,10804,11088,11952,11668,11236,11520]⟩,
  ⟨[23,13,18],7,2,[]⟩,
  ⟨[27,42,32],7,2,[]⟩],[]⟩
theorem job146_542 : Job ex146 9 ⟨5,4,2⟩ :=
  root_branch (p := order146_542) (checked (by decide +kernel))

private def order146_551 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,6,7,8,13,18,23,28,9],7,2,[]⟩,
  ⟨[10,11,14,15,16],7,2,[]⟩,
  ⟨[19,24,29,20,21],7,2,[3892,6484]⟩,
  ⟨[25,26,30,31],7,2,[4322,4392,3460]⟩],[]⟩
theorem job146_551 : Job ex146 9 ⟨5,5,1⟩ :=
  root_branch (p := order146_551) (checked (by decide +kernel))

private def order146_552 : Plan := ⟨[
  ⟨[0,1,2,3,4,9,14,19,24,29,34,39,44,49],7,2,[11592,12024,11160]⟩,
  ⟨[50,51,52,47],7,2,[10805,10728]⟩,
  ⟨[45,46,40,30,35],7,2,[]⟩,
  ⟨[41,42],7,2,[14580]⟩,
  ⟨[31,32,36,37,5],7,2,[13716,14076,13500]⟩,
  ⟨[6,7,12,10,11],7,2,[]⟩],[]⟩
theorem job146_552 : Job ex146 9 ⟨5,5,2⟩ :=
  root_branch (p := order146_552) (checked (by decide +kernel))

private def order146_561 : Plan := ⟨[
  ⟨[2,3,14,22,9,0,19,1,24,4,29,20,21,10],7,2,[14278,13414,14277]⟩,
  ⟨[11,12,15,16,17],7,2,[]⟩],[]⟩
theorem job146_561 : Job ex146 9 ⟨5,6,1⟩ :=
  root_branch (p := order146_561) (checked (by decide +kernel))

private def order146_562 : Plan := ⟨[
  ⟨[0,1,10,52,42,7,17,37,47,2,12,22,27,32],7,2,[]⟩,
  ⟨[57,8,9,13],7,2,[]⟩,
  ⟨[14,15,20,18,19],7,2,[]⟩,
  ⟨[23,24,25,38],7,2,[]⟩,
  ⟨[39,40,45,43,44],7,2,[]⟩],[]⟩
theorem job146_562 : Job ex146 9 ⟨5,6,2⟩ :=
  root_branch (p := order146_562) (checked (by decide +kernel))

private def order146_611 : Plan := ⟨[
  ⟨[1,12,3,16,7,8,13,9,14,10,15,0,2,4,6,11],7,2,[]⟩],[]⟩
theorem job146_611 : Job ex146 9 ⟨6,1,1⟩ :=
  root_branch (p := order146_611) (checked (by decide +kernel))

private def order146_612 : Plan := ⟨[
  ⟨[1,12,3,6,2,4,7,0,8,5,13,15,10,16,9,14],7,2,[]⟩],[]⟩
theorem job146_612 : Job ex146 9 ⟨6,1,2⟩ :=
  root_branch (p := order146_612) (checked (by decide +kernel))

private def order146_621 : Plan := ⟨[
  ⟨[0,1,10,16,2,3,4,11,17,5,6,12,18,7,8,9],7,2,[]⟩],[]⟩
theorem job146_621 : Job ex146 9 ⟨6,2,1⟩ :=
  root_branch (p := order146_621) (checked (by decide +kernel))

private def order146_622 : Plan := ⟨[
  ⟨[0,1,17,23,2,3,4,5,11,7,13,18,24,6,12],7,2,[14257]⟩],[]⟩
theorem job146_622 : Job ex146 9 ⟨6,2,2⟩ :=
  root_branch (p := order146_622) (checked (by decide +kernel))

private def order146_631 : Plan := ⟨[
  ⟨[0,1,2,8,14,20,3,4,5,6,7,9,15,21],7,2,[13464,12967,13896,13032]⟩,
  ⟨[10,16,22,11,17,23],7,2,[]⟩],[]⟩
theorem job146_631 : Job ex146 9 ⟨6,3,1⟩ :=
  root_branch (p := order146_631) (checked (by decide +kernel))

private def order146_632 : Plan := ⟨[
  ⟨[0,1,2,22,28,34,3,4,10,16,6,12,18,23,29,35],7,2,[11381,14333,14690]⟩,
  ⟨[5,11,17,25,31,37],7,2,[]⟩],[]⟩
theorem job146_632 : Job ex146 9 ⟨6,3,2⟩ :=
  root_branch (p := order146_632) (checked (by decide +kernel))

private def order146_641 : Plan := ⟨[
  ⟨[0,1,2,12,18,24,6,3,4,5,8,14,20,26,7],7,2,[13104,13970,13968,14834]⟩,
  ⟨[13,19,25,9,15,21,27],7,2,[]⟩],[]⟩
theorem job146_641 : Job ex146 9 ⟨6,4,1⟩ :=
  root_branch (p := order146_641) (checked (by decide +kernel))

private def order146_642 : Plan := ⟨[
  ⟨[0,1,2,33,39,45,27,3,9,15,21,5,11,17,23,6],7,2,[]⟩,
  ⟨[12,18,24,46,28,34,40],7,2,[]⟩,
  ⟨[47,29,35,41,4],7,2,[]⟩],[]⟩
theorem job146_642 : Job ex146 9 ⟨6,4,2⟩ :=
  root_branch (p := order146_642) (checked (by decide +kernel))

private def order146_651 : Plan := ⟨[
  ⟨[0,1,22,28,16,2,3,4,10,6,30,5,11,17,23,29],7,2,[13464,14329]⟩,
  ⟨[7,12,18,24,13,19],7,2,[]⟩,
  ⟨[25,31,8,14,20,26,32],7,2,[]⟩],[]⟩
theorem job146_651 : Job ex146 9 ⟨6,5,1⟩ :=
  root_branch (p := order146_651) (checked (by decide +kernel))

private def order146_652 : Plan := ⟨[
  ⟨[0,1,50,56,44,32,38,2,8,14,20,26,4,5],7,2,[]⟩,
  ⟨[57,58,3,9,15],7,2,[]⟩,
  ⟨[21,27,10,16],7,2,[]⟩,
  ⟨[22,28,29,23],7,2,[]⟩,
  ⟨[11,17,33,39],7,2,[]⟩],[]⟩
theorem job146_652 : Job ex146 9 ⟨6,5,2⟩ :=
  root_branch (p := order146_652) (checked (by decide +kernel))

private def order146_661 : Plan := ⟨[
  ⟨[0,8,1,14,20,26,2,32,4,9,12,15,18,21,24,27],7,2,[]⟩],[]⟩
theorem job146_661 : Job ex146 9 ⟨6,6,1⟩ :=
  root_branch (p := order146_661) (checked (by decide +kernel))

private def order146_662 : Plan := ⟨[
  ⟨[0,49,61,7,19,43,55,1,13,25,31,37,67,3,4,11],7,2,[]⟩],[]⟩
theorem job146_662 : Job ex146 9 ⟨6,6,2⟩ :=
  root_branch (p := order146_662) (checked (by decide +kernel))

theorem hard146 : ∀ ⦃A B⦄, Hard ex146 9 A B →
    (Enumeration.Grid.encode ex146.s A, Enumeration.Grid.encode ex146.s B) ∈ extra ex146 := by
  apply complete (vs := [
    ⟨3,1,1⟩,⟨3,1,2⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,3,1⟩,⟨3,3,2⟩,
    ⟨3,4,1⟩,⟨3,4,2⟩,⟨3,5,1⟩,⟨3,5,2⟩,⟨3,6,1⟩,⟨3,6,2⟩,
    ⟨4,1,1⟩,⟨4,1,2⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,3,1⟩,⟨4,3,2⟩,
    ⟨4,4,1⟩,⟨4,4,2⟩,⟨4,5,1⟩,⟨4,5,2⟩,⟨4,6,1⟩,⟨4,6,2⟩,
    ⟨5,1,1⟩,⟨5,1,2⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,3,1⟩,⟨5,3,2⟩,
    ⟨5,4,1⟩,⟨5,4,2⟩,⟨5,5,1⟩,⟨5,5,2⟩,⟨5,6,1⟩,⟨5,6,2⟩,
    ⟨6,1,1⟩,⟨6,1,2⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨6,3,1⟩,⟨6,3,2⟩,
    ⟨6,4,1⟩,⟨6,4,2⟩,⟨6,5,1⟩,⟨6,5,2⟩,⟨6,6,1⟩,⟨6,6,2⟩]) (by decide +kernel)
  refine cons job146_311 ?_
  refine cons job146_312 ?_
  refine cons job146_321 ?_
  refine cons job146_322 ?_
  refine cons job146_331 ?_
  refine cons job146_332 ?_
  refine cons job146_341 ?_
  refine cons job146_342 ?_
  refine cons job146_351 ?_
  refine cons job146_352 ?_
  refine cons job146_361 ?_
  refine cons job146_362 ?_
  refine cons job146_411 ?_
  refine cons job146_412 ?_
  refine cons job146_421 ?_
  refine cons job146_422 ?_
  refine cons job146_431 ?_
  refine cons job146_432 ?_
  refine cons job146_441 ?_
  refine cons job146_442 ?_
  refine cons job146_451 ?_
  refine cons job146_452 ?_
  refine cons job146_461 ?_
  refine cons job146_462 ?_
  refine cons job146_511 ?_
  refine cons job146_512 ?_
  refine cons job146_521 ?_
  refine cons job146_522 ?_
  refine cons job146_531 ?_
  refine cons job146_532 ?_
  refine cons job146_541 ?_
  refine cons job146_542 ?_
  refine cons job146_551 ?_
  refine cons job146_552 ?_
  refine cons job146_561 ?_
  refine cons job146_562 ?_
  refine cons job146_611 ?_
  refine cons job146_612 ?_
  refine cons job146_621 ?_
  refine cons job146_622 ?_
  refine cons job146_631 ?_
  refine cons job146_632 ?_
  refine cons job146_641 ?_
  refine cons job146_642 ?_
  refine cons job146_651 ?_
  refine cons job146_652 ?_
  refine cons job146_661 ?_
  refine cons job146_662 ?_
  exact done _ _

end Diffraction.Atlas.P25
