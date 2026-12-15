import Diffraction.Recovery.ShotProof

/-!
# Kernel enclosures for all twelve entries of the shot-noise table

Each proof checks the integer recurrence for every admissible level.
The interval endpoints concern the exact worst conditional probability,
including the full infinite tails and midpoint ties.
-/

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false
namespace Diffraction.Recovery.Shot

theorem plane_16 : Rounded plane 16 4145 10000 := by
  unfold Rounded
  exact row_correct (w := (63,true)) (n := 320) (by decide +kernel) (by decide +kernel)

theorem plane_64 : Rounded plane 64 3120 10000 := by
  unfold Rounded
  exact row_correct (w := (64,false)) (n := 640) (by decide +kernel) (by decide +kernel)

theorem plane_128 : Rounded plane 128 2418 10000 := by
  unfold Rounded
  exact row_correct (w := (64,false)) (n := 906) (by decide +kernel) (by decide +kernel)

private theorem plane_2048_36 :
    check (wrong plane 2048 false) (2048*36) 3621 0 467 200000 := by
  decide +kernel

private theorem plane_2048_37 :
    check (wrong plane 2048 true) (2048*37) 3621 0 467 200000 := by
  decide +kernel

private theorem plane_2048_39 :
    check (wrong plane 2048 true) (2048*39) 3621 0 467 200000 := by
  decide +kernel

private theorem plane_2048_43 :
    check (wrong plane 2048 false) (2048*43) 3621 0 467 200000 := by
  decide +kernel

private theorem plane_2048_48 :
    check (wrong plane 2048 true) (2048*48) 3621 0 467 200000 := by
  decide +kernel

private theorem plane_2048_52 :
    check (wrong plane 2048 true) (2048*52) 3621 0 467 200000 := by
  decide +kernel

private theorem plane_2048_57 :
    check (wrong plane 2048 false) (2048*57) 3621 0 467 200000 := by
  decide +kernel

private theorem plane_2048_61 :
    check (wrong plane 2048 true) (2048*61) 3621 0 467 200000 := by
  decide +kernel

private theorem plane_2048_63 :
    check (wrong plane 2048 true) (2048*63) 3621 0 467 200000 := by
  decide +kernel

private theorem plane_2048_64 :
    check (wrong plane 2048 false) (2048*64) 3621 465 467 200000 := by
  decide +kernel

theorem plane_2048 : Rounded plane 2048 233 100000 := by
  unfold Rounded
  apply row_correct (xs := plane) (w := (64,false)) (n := 3621) (by decide +kernel)
  unfold row
  simp only [plane,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨plane_2048_36,
    plane_2048_37,
    plane_2048_39,
    plane_2048_43,
    plane_2048_48,
    plane_2048_52,
    plane_2048_57,
    plane_2048_61,
    plane_2048_63,
    plane_2048_64,trivial⟩

theorem forced_16 : Rounded forced 16 1694 10000 := by
  unfold Rounded
  exact row_correct (w := (61,true)) (n := 323) (by decide +kernel) (by decide +kernel)

theorem forced_64 : Rounded forced 64 236 10000 := by
  unfold Rounded
  exact row_correct (w := (65,false)) (n := 645) (by decide +kernel) (by decide +kernel)

theorem forced_128 : Rounded forced 128 245 100000 := by
  unfold Rounded
  exact row_correct (w := (65,false)) (n := 913) (by decide +kernel) (by decide +kernel)

private theorem forced_2048_37 :
    check (wrong forced 2048 false) (2048*37) 3649 0 1 1000000000000 := by
  decide +kernel

private theorem forced_2048_41 :
    check (wrong forced 2048 true) (2048*41) 3649 0 1 1000000000000 := by
  decide +kernel

private theorem forced_2048_49 :
    check (wrong forced 2048 false) (2048*49) 3649 0 1 1000000000000 := by
  decide +kernel

private theorem forced_2048_53 :
    check (wrong forced 2048 false) (2048*53) 3649 0 1 1000000000000 := by
  decide +kernel

private theorem forced_2048_61 :
    check (wrong forced 2048 true) (2048*61) 3649 0 1 1000000000000 := by
  decide +kernel

private theorem forced_2048_65 :
    check (wrong forced 2048 false) (2048*65) 3649 0 1 1000000000000 := by
  decide +kernel

theorem forced_2048 : LessThan forced 2048 1000000000000 := by
  unfold LessThan
  apply row_correct (xs := forced) (w := (37,false)) (n := 3649) (by decide +kernel)
  unfold row
  simp only [forced,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨forced_2048_37,
    forced_2048_41,
    forced_2048_49,
    forced_2048_53,
    forced_2048_61,
    forced_2048_65,trivial⟩

theorem repeater_16 : Rounded repeater 16 1537 10000 := by
  unfold Rounded
  exact row_correct (w := (724,true)) (n := 1087) (by decide +kernel) (by decide +kernel)

theorem repeater_64 : Rounded repeater 64 196 10000 := by
  unfold Rounded
  exact row_correct (w := (738,false)) (n := 2174) (by decide +kernel) (by decide +kernel)

theorem repeater_128 : Rounded repeater 128 176 100000 := by
  unfold Rounded
  exact row_correct (w := (738,false)) (n := 3074) (by decide +kernel) (by decide +kernel)

private theorem repeater_2048_634 :
    check (wrong repeater 2048 false) (2048*634) 12294 0 1 1000000000000 := by
  decide +kernel

private theorem repeater_2048_648 :
    check (wrong repeater 2048 true) (2048*648) 12294 0 1 1000000000000 := by
  decide +kernel

private theorem repeater_2048_650 :
    check (wrong repeater 2048 true) (2048*650) 12294 0 1 1000000000000 := by
  decide +kernel

private theorem repeater_2048_680 :
    check (wrong repeater 2048 false) (2048*680) 12294 0 1 1000000000000 := by
  decide +kernel

private theorem repeater_2048_692 :
    check (wrong repeater 2048 false) (2048*692) 12294 0 1 1000000000000 := by
  decide +kernel

private theorem repeater_2048_722 :
    check (wrong repeater 2048 true) (2048*722) 12294 0 1 1000000000000 := by
  decide +kernel

private theorem repeater_2048_724 :
    check (wrong repeater 2048 true) (2048*724) 12294 0 1 1000000000000 := by
  decide +kernel

private theorem repeater_2048_738 :
    check (wrong repeater 2048 false) (2048*738) 12294 0 1 1000000000000 := by
  decide +kernel

theorem repeater_2048 : LessThan repeater 2048 1000000000000 := by
  unfold LessThan
  apply row_correct (xs := repeater) (w := (634,false)) (n := 12294) (by decide +kernel)
  unfold row
  simp only [repeater,List.all_cons,List.all_nil,Bool.and_eq_true]
  exact ⟨repeater_2048_634,
    repeater_2048_648,
    repeater_2048_650,
    repeater_2048_680,
    repeater_2048_692,
    repeater_2048_722,
    repeater_2048_724,
    repeater_2048_738,trivial⟩

end Diffraction.Recovery.Shot

