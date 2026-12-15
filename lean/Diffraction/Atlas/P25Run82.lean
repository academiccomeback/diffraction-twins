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

private def order82_311 : Plan := ⟨[
  ⟨[4,48,7,20,24,40,43,5,6,49,41,42,21,22,23],7,2,[]⟩],[]⟩
theorem job82_311 : Job ex82 8 ⟨3,1,1⟩ :=
  root_branch (p := order82_311) (checked (by decide +kernel))

private def order82_312 : Plan := ⟨[
  ⟨[4,20,32,35,8,24,7,23,5,6,21,22,33,36],7,2,[5766,7351,5694,7566,5910,5838,9082,7638]⟩,
  ⟨[9,10,11,25,26,27],7,2,[]⟩],[]⟩
theorem job82_312 : Job ex82 8 ⟨3,1,2⟩ :=
  root_branch (p := order82_312) (checked (by decide +kernel))

private def order82_313 : Plan := ⟨[
  ⟨[4,19,8,22,7,16,11,0,3,12,15,5,6,20],7,2,[]⟩,
  ⟨[17,23,9,10],7,2,[]⟩],[]⟩
theorem job82_313 : Job ex82 8 ⟨3,1,3⟩ :=
  root_branch (p := order82_313) (checked (by decide +kernel))

private def order82_321 : Plan := ⟨[
  ⟨[12,13,14,16,17,18,36,37,39,40,15,19,20,21,22,23],7,2,[7080,7801,7152,7370,7872,7371,8232]⟩,
  ⟨[0,1,2,3,4,8],7,2,[8208,8209,8210,8280,7802,8211]⟩,
  ⟨[5,6,7,9,10,11],7,2,[7777,6919,7848,7778]⟩,
  ⟨[32,33,34,35,24,28],7,2,[4824,4753]⟩,
  ⟨[25,26,27,29,30,31],7,2,[]⟩],[]⟩
theorem job82_321 : Job ex82 8 ⟨3,2,1⟩ :=
  root_branch (p := order82_321) (checked (by decide +kernel))

private def order82_322 : Plan := ⟨[
  ⟨[24,25,27,28,30,31,33,34,12,15,13,14,20,23,21,22],7,2,[]⟩,
  ⟨[16,19,17,18],7,2,[]⟩,
  ⟨[0,3,1,2],7,2,[4824,4753,4752,4754]⟩,
  ⟨[8,11,9,10],7,2,[3024,3096,3025,1368,1440,3168,3240]⟩,
  ⟨[4,7,5,6],7,2,[]⟩],[]⟩
theorem job82_322 : Job ex82 8 ⟨3,2,2⟩ :=
  root_branch (p := order82_322) (checked (by decide +kernel))

private def order82_323 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,6,7,8,9,10,11],7,2,[]⟩,
  ⟨[18,19,21,22],7,2,[]⟩,
  ⟨[12,15],7,2,[12985,13417,13416]⟩,
  ⟨[13,16,24,27],7,2,[13104]⟩],[]⟩
theorem job82_323 : Job ex82 8 ⟨3,2,3⟩ :=
  root_branch (p := order82_323) (checked (by decide +kernel))

private def order82_331 : Plan := ⟨[
  ⟨[8,9,10,12,13,14,24,27,28,30,31,25,11,15,0,4],7,2,[7584,8232,7801,7872,7656,8304]⟩,
  ⟨[1,2,3,5,6,7],7,2,[]⟩],[]⟩
theorem job82_331 : Job ex82 8 ⟨3,3,1⟩ :=
  root_branch (p := order82_331) (checked (by decide +kernel))

private def order82_332 : Plan := ⟨[
  ⟨[16,17,19,20,22,23,25,26,28,29,31,32,0,4,3,7,1],7,2,[]⟩,
  ⟨[5,2,6],7,2,[]⟩,
  ⟨[8,12,11],7,2,[]⟩,
  ⟨[15,9,13],7,2,[3892,3460,4324]⟩,
  ⟨[10,14],7,2,[]⟩],[]⟩
theorem job82_332 : Job ex82 8 ⟨3,3,2⟩ :=
  root_branch (p := order82_332) (checked (by decide +kernel))

private def order82_333 : Plan := ⟨[
  ⟨[0,1,2,4,5,6,17,18,20,21,23,24,3,7],7,2,[12555,12552,12768,12985]⟩,
  ⟨[8,9,32,33],7,2,[13392,4752,13056]⟩,
  ⟨[11,12,14,15,26,29],7,2,[]⟩],[]⟩
theorem job82_333 : Job ex82 8 ⟨3,3,3⟩ :=
  root_branch (p := order82_333) (checked (by decide +kernel))

private def order82_341 : Plan := ⟨[
  ⟨[0,15,4,18,3,12,8,21,11,7,5,6,19,16,13],7,2,[]⟩,
  ⟨[1,2,22,9,10],7,2,[]⟩],[]⟩
theorem job82_341 : Job ex82 8 ⟨3,4,1⟩ :=
  root_branch (p := order82_341) (checked (by decide +kernel))

private def order82_342 : Plan := ⟨[
  ⟨[0,1,2,4,5,6,11,14,15,23,26,27,3,7,12,24],7,2,[]⟩],[]⟩
theorem job82_342 : Job ex82 8 ⟨3,4,2⟩ :=
  root_branch (p := order82_342) (checked (by decide +kernel))

private def order82_343 : Plan := ⟨[
  ⟨[0,1,2,19,22,23,3,20,7,34,35,8,4,37,38,5],7,2,[]⟩],[]⟩
theorem job82_343 : Job ex82 8 ⟨3,4,3⟩ :=
  root_branch (p := order82_343) (checked (by decide +kernel))

private def order82_411 : Plan := ⟨[
  ⟨[15,16,17,36,37,38,18,19,20,0,1,2,3,4,5],7,2,[7353,7494,7352,7854,5904,5620,5832]⟩],[]⟩
theorem job82_411 : Job ex82 8 ⟨4,1,1⟩ :=
  root_branch (p := order82_411) (checked (by decide +kernel))

private def order82_412 : Plan := ⟨[
  ⟨[3,4,5,15,16,17,24,25,26,28,29,30],7,2,[5838,5766,7352,7354,9294,9081,7638]⟩,
  ⟨[6,7,8,18,19,20],7,2,[]⟩],[]⟩
theorem job82_412 : Job ex82 8 ⟨4,1,2⟩ :=
  root_branch (p := order82_412) (checked (by decide +kernel))

private def order82_413 : Plan := ⟨[
  ⟨[3,4,5,16,17,18,12,6,20,8,7,13,14,21,22],7,2,[]⟩],[]⟩
theorem job82_413 : Job ex82 8 ⟨4,1,3⟩ :=
  root_branch (p := order82_413) (checked (by decide +kernel))

private def order82_421 : Plan := ⟨[
  ⟨[27,28,29,31,32,33,0,1,2,3,4,5,6,7,8],7,2,[5400,6048,5328,5620,5472]⟩,
  ⟨[24,25,26],7,2,[4824,4752,5617,4753,4754,4896,5619]⟩,
  ⟨[18,19,20,21,22,23],7,2,[4104,8976,8832]⟩,
  ⟨[9,10,11],7,2,[10032,9961,9960,10104]⟩,
  ⟨[12,13,14,15,16,17],7,2,[]⟩],[]⟩
theorem job82_421 : Job ex82 8 ⟨4,2,1⟩ :=
  root_branch (p := order82_421) (checked (by decide +kernel))

private def order82_422 : Plan := ⟨[
  ⟨[18,19,20,22,23,24,26,27,28,30,31,32,0,2,1,6,8,7],7,2,[]⟩,
  ⟨[3,5,4],7,2,[]⟩,
  ⟨[9,11,10],7,2,[]⟩,
  ⟨[15,17,16],7,2,[3025,3024,4824,3096,1296,3026,1368]⟩,
  ⟨[12,14,13],7,2,[]⟩],[]⟩
theorem job82_422 : Job ex82 8 ⟨4,2,2⟩ :=
  root_branch (p := order82_422) (checked (by decide +kernel))

private def order82_423 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,17,18,19,21,22,23,6,7,8],7,2,[12336,12264,13056,12696,12987]⟩,
  ⟨[9,13,25,29],7,2,[12888,12533,13128,12192,12768]⟩,
  ⟨[10,11,14,15],7,2,[]⟩],[]⟩
theorem job82_423 : Job ex82 8 ⟨4,2,3⟩ :=
  root_branch (p := order82_423) (checked (by decide +kernel))

private def order82_431 : Plan := ⟨[
  ⟨[6,7,8,9,10,11,18,19,20,22,23,24,26,27,28],7,2,[7371,7080,7372,7370,7872,7656,8016]⟩,
  ⟨[0,1,2,3,4,5],7,2,[6920,7777,7346,6050,6915]⟩,
  ⟨[12,13,14,15,16,17],7,2,[4032,3458,8736,9408]⟩],[]⟩
theorem job82_431 : Job ex82 8 ⟨4,3,1⟩ :=
  root_branch (p := order82_431) (checked (by decide +kernel))

private def order82_432 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,20,16,32,24],7,2,[]⟩,
  ⟨[28,13],7,2,[]⟩,
  ⟨[25,21],7,2,[]⟩,
  ⟨[33,17],7,2,[]⟩,
  ⟨[29,14],7,2,[]⟩,
  ⟨[26,22],7,2,[]⟩,
  ⟨[34,18],7,2,[3892,4752,3026]⟩,
  ⟨[30],7,2,[4176]⟩],[]⟩
theorem job82_432 : Job ex82 8 ⟨4,3,2⟩ :=
  root_branch (p := order82_432) (checked (by decide +kernel))

private def order82_433 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,6,7,8,10,11,12,38,34,14,30],7,2,[]⟩,
  ⟨[15,16,39,40],7,2,[4753,10656,10512,11232,4824,4752,11088]⟩,
  ⟨[31,32,35,36,18,22,26],7,2,[]⟩],[]⟩
theorem job82_433 : Job ex82 8 ⟨4,3,3⟩ :=
  root_branch (p := order82_433) (checked (by decide +kernel))

private def order82_441 : Plan := ⟨[
  ⟨[0,13,3,17,2,9,6,21,8,5,4,14,15,1,7],7,2,[14265,12538]⟩,
  ⟨[18,19,10,11,22,23],7,2,[]⟩],[]⟩
theorem job82_441 : Job ex82 8 ⟨4,4,1⟩ :=
  root_branch (p := order82_441) (checked (by decide +kernel))

private def order82_442 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,10,11,12,26,27,28,14,30],7,2,[12535,12750,10878,10950,12538,14265,14263,12822,14264]⟩,
  ⟨[15,16,31,32,6,22],7,2,[]⟩,
  ⟨[18,34,7,8,23,24],7,2,[]⟩],[]⟩
theorem job82_442 : Job ex82 8 ⟨4,4,2⟩ :=
  root_branch (p := order82_442) (checked (by decide +kernel))

private def order82_443 : Plan := ⟨[
  ⟨[0,1,2,3,15,7,11,47,35,43,39,4,16,8,12,5],7,2,[]⟩,
  ⟨[17,9,13,36],7,2,[]⟩,
  ⟨[48,40,44,37],7,2,[]⟩,
  ⟨[49,41,45,19],7,2,[]⟩],[]⟩
theorem job82_443 : Job ex82 8 ⟨4,4,3⟩ :=
  root_branch (p := order82_443) (checked (by decide +kernel))

private def order82_511 : Plan := ⟨[
  ⟨[2,3,24,27,10,11,25,26,12,13,0,1,4,5,18,19],7,2,[]⟩],[]⟩
theorem job82_511 : Job ex82 8 ⟨5,1,1⟩ :=
  root_branch (p := order82_511) (checked (by decide +kernel))

private def order82_512 : Plan := ⟨[
  ⟨[2,3,10,11,16,19,21,24,4,5,12,13,17,18,22,23],7,2,[]⟩],[]⟩
theorem job82_512 : Job ex82 8 ⟨5,1,2⟩ :=
  root_branch (p := order82_512) (checked (by decide +kernel))

private def order82_513 : Plan := ⟨[
  ⟨[2,3,13,14,8,4,18,5,0,1,15,16,6,7,9],7,2,[]⟩],[]⟩
theorem job82_513 : Job ex82 8 ⟨5,1,3⟩ :=
  root_branch (p := order82_513) (checked (by decide +kernel))

private def order82_521 : Plan := ⟨[
  ⟨[18,19,20,21,23,24,25,26,0,1,2,3,4,5,16,17],7,2,[5472,5619,4968,4754,5760,4824,5620]⟩,
  ⟨[12,13,14,15,6,7],7,2,[4755,10032,9961]⟩,
  ⟨[8,9,10,11],7,2,[]⟩],[]⟩
theorem job82_521 : Job ex82 8 ⟨5,2,1⟩ :=
  root_branch (p := order82_521) (checked (by decide +kernel))

private def order82_522 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,6,7,8,9,10,11,12,17,27,22,13],7,2,[]⟩,
  ⟨[18,23,28],7,2,[]⟩,
  ⟨[15,20,25],7,2,[3892,4324,3460,3466]⟩,
  ⟨[30,14,19],7,2,[]⟩],[]⟩
theorem job82_522 : Job ex82 8 ⟨5,2,2⟩ :=
  root_branch (p := order82_522) (checked (by decide +kernel))

private def order82_523 : Plan := ⟨[
  ⟨[0,1,2,3,16,17,21,22,4,5,6,11,26,31],7,2,[12456]⟩,
  ⟨[18,19,23,24,7,12],7,2,[]⟩],[]⟩
theorem job82_523 : Job ex82 8 ⟨5,2,3⟩ :=
  root_branch (p := order82_523) (checked (by decide +kernel))

private def order82_531 : Plan := ⟨[
  ⟨[4,5,6,7,12,13,17,18,22,23,0,1,2,3,14,15],7,2,[]⟩,
  ⟨[19,20,24,25],7,2,[7778,7488,7848,7776,7777]⟩,
  ⟨[8,9,10,11],7,2,[]⟩],[]⟩
theorem job82_531 : Job ex82 8 ⟨5,3,1⟩ :=
  root_branch (p := order82_531) (checked (by decide +kernel))

private def order82_532 : Plan := ⟨[
  ⟨[0,1,2,3,4,5,6,7,8,23,13,18,28,33,9,24],7,2,[]⟩,
  ⟨[14,19,29,34],7,2,[]⟩,
  ⟨[10,11,25,26],7,2,[]⟩,
  ⟨[15,16,20,21,30,31,35,36],7,2,[]⟩],[]⟩
theorem job82_532 : Job ex82 8 ⟨5,3,2⟩ :=
  root_branch (p := order82_532) (checked (by decide +kernel))

private def order82_533 : Plan := ⟨[
  ⟨[0,1,2,3,4,14,9,44,34,39,5,15,10,7,17,12,6],7,2,[10656,10804,10805,11088,11236]⟩,
  ⟨[16,11,35],7,2,[10440,11016,10584,10944,11448]⟩,
  ⟨[45,40,37],7,2,[]⟩,
  ⟨[47,42,36],7,2,[]⟩],[]⟩
theorem job82_533 : Job ex82 8 ⟨5,3,3⟩ :=
  root_branch (p := order82_533) (checked (by decide +kernel))

private def order82_541 : Plan := ⟨[
  ⟨[2,3,16,17,11,0,1,6,21,4,5,18,19,12,13,14],7,2,[]⟩],[]⟩
theorem job82_541 : Job ex82 8 ⟨5,4,1⟩ :=
  root_branch (p := order82_541) (checked (by decide +kernel))

private def order82_542 : Plan := ⟨[
  ⟨[0,1,2,3,14,15,34,35,9,29,4,24,19,39],7,2,[12894,11166]⟩,
  ⟨[16,17,36,37,10,30],7,2,[13260,14982,12976,14703,11526,14916,14844,14700]⟩,
  ⟨[11,12,31,32,5,25],7,2,[]⟩],[]⟩
theorem job82_542 : Job ex82 8 ⟨5,4,2⟩ :=
  root_branch (p := order82_542) (checked (by decide +kernel))

private def order82_543 : Plan := ⟨[
  ⟨[0,1,2,17,7,12,57,42,52,47,3,18,8,13,5,20],7,2,[]⟩,
  ⟨[10,15,4,19],7,2,[]⟩,
  ⟨[9,14,43,58],7,2,[]⟩,
  ⟨[48,53,45,60],7,2,[]⟩,
  ⟨[50,55,44,59],7,2,[]⟩,
  ⟨[49,54,22,27],7,2,[]⟩,
  ⟨[37,32,23,38],7,2,[]⟩,
  ⟨[28,33,25,40],7,2,[]⟩,
  ⟨[30,35,24,39],7,2,[]⟩,
  ⟨[29,34],7,2,[]⟩],[]⟩
theorem job82_543 : Job ex82 8 ⟨5,4,3⟩ :=
  root_branch (p := order82_543) (checked (by decide +kernel))

private def order82_611 : Plan := ⟨[
  ⟨[1,12,10,16,5,6,13,0,14,2,15,9,11,4,7,3],7,2,[]⟩],[]⟩
theorem job82_611 : Job ex82 8 ⟨6,1,1⟩ :=
  root_branch (p := order82_611) (checked (by decide +kernel))

private def order82_612 : Plan := ⟨[
  ⟨[1,5,8,14,2,6,9,15,0,4,10,16,3,7,11,17],7,2,[]⟩],[]⟩
theorem job82_612 : Job ex82 8 ⟨6,1,2⟩ :=
  root_branch (p := order82_612) (checked (by decide +kernel))

private def order82_613 : Plan := ⟨[
  ⟨[1,4,2,10,16,0,3,11,12,5,6,7,13,14,17,18],7,2,[]⟩],[]⟩
theorem job82_613 : Job ex82 8 ⟨6,1,3⟩ :=
  root_branch (p := order82_613) (checked (by decide +kernel))

private def order82_621 : Plan := ⟨[
  ⟨[0,1,9,15,2,3,4,5,10,16,11,17,8,6,7],7,2,[]⟩],[]⟩
theorem job82_621 : Job ex82 8 ⟨6,2,1⟩ :=
  root_branch (p := order82_621) (checked (by decide +kernel))

private def order82_622 : Plan := ⟨[
  ⟨[0,1,3,4,6,12,18,24,2,5,7,13,19,25],7,2,[12174,12168]⟩,
  ⟨[8,14,20,26],7,2,[]⟩],[]⟩
theorem job82_622 : Job ex82 8 ⟨6,2,2⟩ :=
  root_branch (p := order82_622) (checked (by decide +kernel))

private def order82_623 : Plan := ⟨[
  ⟨[0,1,3,9,2,15,21,27,33,16,22,17,23,4,10],7,2,[]⟩],[]⟩
theorem job82_623 : Job ex82 8 ⟨6,2,3⟩ :=
  root_branch (p := order82_623) (checked (by decide +kernel))

private def order82_631 : Plan := ⟨[
  ⟨[0,1,12,18,6,2,3,4,5,8,14,20,7,13,19,9],7,2,[]⟩,
  ⟨[15,21,10,16,22],7,2,[]⟩],[]⟩
theorem job82_631 : Job ex82 8 ⟨6,3,1⟩ :=
  root_branch (p := order82_631) (checked (by decide +kernel))

private def order82_632 : Plan := ⟨[
  ⟨[0,1,2,3,10,16,28,34,4,22,6,24,12,18,30,36],7,2,[11810,12672,11376,13104]⟩,
  ⟨[5,23,11,17,29,35],7,2,[]⟩],[]⟩
theorem job82_632 : Job ex82 8 ⟨6,3,2⟩ :=
  root_branch (p := order82_632) (checked (by decide +kernel))

private def order82_633 : Plan := ⟨[
  ⟨[0,1,2,8,14,20,26,32,38,44,50,3,9,15,4],7,2,[]⟩],[]⟩
theorem job82_633 : Job ex82 8 ⟨6,3,3⟩ :=
  root_branch (p := order82_633) (checked (by decide +kernel))

private def order82_641 : Plan := ⟨[
  ⟨[0,9,1,15,2,3,21,5,10,13,16,19,23,4,6,11],7,2,[]⟩],[]⟩
theorem job82_641 : Job ex82 8 ⟨6,4,1⟩ :=
  root_branch (p := order82_641) (checked (by decide +kernel))

private def order82_642 : Plan := ⟨[
  ⟨[0,1,8,32,14,38,2,26,20,44,4,28,9,33,12,36],7,2,[]⟩,
  ⟨[15,39,18,42,22,46],7,2,[]⟩],[]⟩
theorem job82_642 : Job ex82 8 ⟨6,4,2⟩ :=
  root_branch (p := order82_642) (checked (by decide +kernel))

private def order82_643 : Plan := ⟨[
  ⟨[0,7,61,31,37,1,13,19,25,43,49,55,67,2,3,4],7,2,[]⟩],[]⟩
theorem job82_643 : Job ex82 8 ⟨6,4,3⟩ :=
  root_branch (p := order82_643) (checked (by decide +kernel))

theorem hard82 : ∀ ⦃A B⦄, Hard ex82 8 A B →
    (Enumeration.Grid.encode ex82.s A, Enumeration.Grid.encode ex82.s B) ∈ extra ex82 := by
  apply complete (vs := [
    ⟨3,1,1⟩,⟨3,1,2⟩,⟨3,1,3⟩,⟨3,2,1⟩,⟨3,2,2⟩,⟨3,2,3⟩,
    ⟨3,3,1⟩,⟨3,3,2⟩,⟨3,3,3⟩,⟨3,4,1⟩,⟨3,4,2⟩,⟨3,4,3⟩,
    ⟨4,1,1⟩,⟨4,1,2⟩,⟨4,1,3⟩,⟨4,2,1⟩,⟨4,2,2⟩,⟨4,2,3⟩,
    ⟨4,3,1⟩,⟨4,3,2⟩,⟨4,3,3⟩,⟨4,4,1⟩,⟨4,4,2⟩,⟨4,4,3⟩,
    ⟨5,1,1⟩,⟨5,1,2⟩,⟨5,1,3⟩,⟨5,2,1⟩,⟨5,2,2⟩,⟨5,2,3⟩,
    ⟨5,3,1⟩,⟨5,3,2⟩,⟨5,3,3⟩,⟨5,4,1⟩,⟨5,4,2⟩,⟨5,4,3⟩,
    ⟨6,1,1⟩,⟨6,1,2⟩,⟨6,1,3⟩,⟨6,2,1⟩,⟨6,2,2⟩,⟨6,2,3⟩,
    ⟨6,3,1⟩,⟨6,3,2⟩,⟨6,3,3⟩,⟨6,4,1⟩,⟨6,4,2⟩,⟨6,4,3⟩]) (by decide +kernel)
  refine cons job82_311 ?_
  refine cons job82_312 ?_
  refine cons job82_313 ?_
  refine cons job82_321 ?_
  refine cons job82_322 ?_
  refine cons job82_323 ?_
  refine cons job82_331 ?_
  refine cons job82_332 ?_
  refine cons job82_333 ?_
  refine cons job82_341 ?_
  refine cons job82_342 ?_
  refine cons job82_343 ?_
  refine cons job82_411 ?_
  refine cons job82_412 ?_
  refine cons job82_413 ?_
  refine cons job82_421 ?_
  refine cons job82_422 ?_
  refine cons job82_423 ?_
  refine cons job82_431 ?_
  refine cons job82_432 ?_
  refine cons job82_433 ?_
  refine cons job82_441 ?_
  refine cons job82_442 ?_
  refine cons job82_443 ?_
  refine cons job82_511 ?_
  refine cons job82_512 ?_
  refine cons job82_513 ?_
  refine cons job82_521 ?_
  refine cons job82_522 ?_
  refine cons job82_523 ?_
  refine cons job82_531 ?_
  refine cons job82_532 ?_
  refine cons job82_533 ?_
  refine cons job82_541 ?_
  refine cons job82_542 ?_
  refine cons job82_543 ?_
  refine cons job82_611 ?_
  refine cons job82_612 ?_
  refine cons job82_613 ?_
  refine cons job82_621 ?_
  refine cons job82_622 ?_
  refine cons job82_623 ?_
  refine cons job82_631 ?_
  refine cons job82_632 ?_
  refine cons job82_633 ?_
  refine cons job82_641 ?_
  refine cons job82_642 ?_
  refine cons job82_643 ?_
  exact done _ _

end Diffraction.Atlas.P25
