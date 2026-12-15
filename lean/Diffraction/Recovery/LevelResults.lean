import Diffraction.Recovery.LevelTables

/-!
# One-frequency readings on the concrete examples

The minimum gaps are attained. For an even-height family member the
quarter-turn detector fails even without measurement noise. A pair of
moves within partially occupied rows illustrates the limitations of
the sixth-turn detector when two sites change.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery.Levels
open Enumeration.Manifest Enumeration.Grid
open Diffraction.Continuum.Check (repeaterA repeaterB)
open scoped Real

theorem plane_amplitudes :
    let ζ := Complex.exp ((π:ℂ)/3 * Complex.I)
    evaluate ![0,1/6,0] (sites (pixels ⟨6,9,1⟩ pa)) = 7*ζ ∧
    evaluate ![0,1/6,0] (sites (pixels ⟨6,9,1⟩ pb)) = 5+3*ζ := by
  change evaluate Mode.sixth.frequency _ = _ ∧ evaluate Mode.sixth.frequency _ = _
  rw [planeA_exact.amplitude,planeB_exact.amplitude]
  norm_num [Mode.value,Mode.z,Mode.angle,root]

theorem forced_amplitudes :
    evaluate ![1/4,-1/4,0] (sites (pixels ⟨7,5,2⟩ fa)) = 7-Complex.I ∧
    evaluate ![1/4,-1/4,0] (sites (pixels ⟨7,5,2⟩ fb)) = 5-5*Complex.I := by
  change evaluate Mode.diagonal.frequency _ = _ ∧ evaluate Mode.diagonal.frequency _ = _
  rw [forcedA_exact.amplitude,forcedB_exact.amplitude]
  norm_num [Mode.value,Mode.diagonal_z,sub_eq_add_neg]

theorem repeater_amplitudes :
    evaluate ![0,1/4,0] (sites (pixels ⟨26,9,1⟩ repeaterA)) = 26+3*Complex.I ∧
    evaluate ![0,1/4,0] (sites (pixels ⟨26,9,1⟩ repeaterB)) = 19+18*Complex.I := by
  change evaluate Mode.quarter.frequency _ = _ ∧ evaluate Mode.quarter.frequency _ = _
  rw [repeaterA_exact.amplitude,repeaterB_exact.amplitude]
  norm_num [Mode.value,Mode.quarter_z]

theorem even_failure :
    evaluate ![0,1/4,0] (sites (pixels ⟨19,6,1⟩ evenA)) =
      -evaluate ![0,1/4,0] (sites (pixels ⟨19,6,1⟩ evenB)) ∧
    ∃ x ∈ Routing.box (dims ⟨19,6,1⟩), ∃ y ∈ Routing.box (dims ⟨19,6,1⟩),
      power (toggle (sites (pixels ⟨19,6,1⟩ evenA)) x) ![0,1/4,0] = 41 ∧
      power (toggle (sites (pixels ⟨19,6,1⟩ evenB)) y) ![0,1/4,0] = 41 := by
  constructor
  · change evaluate Mode.quarter.frequency _ = -evaluate Mode.quarter.frequency _
    rw [evenA_exact.amplitude,evenB_exact.amplitude]
    norm_num [Mode.value,Mode.quarter_z]
    ring
  obtain ⟨x,hx,e⟩ := evenA_exact.realized (v := 41) (by decide +kernel)
  obtain ⟨y,hy,f⟩ := evenB_exact.realized (v := 41) (by decide +kernel)
  exact ⟨x,hx,y,hy,by simpa [Mode.frequency] using e,by simpa [Mode.frequency] using f⟩

def Attained (d : Mode) (s : Shape) (a b : ℕ) (L : ℝ) : Prop :=
  ∃ x ∈ Routing.box (dims s), ∃ y ∈ Routing.box (dims s),
    |power (toggle (sites (pixels s a)) x) d.frequency -
     power (toggle (sites (pixels s b)) y) d.frequency| = L

theorem attained {d : Mode} {s : Shape} {a b c c' : ℕ} {p p' : Pair}
    {h h' : Histogram} {x y : ℕ} {L : ℝ}
    (ha : Exact d s a p c h) (hb : Exact d s b p' c' h')
    (hx : x ∈ expand h) (hy : y ∈ expand h') (e : |(x:ℝ)-y| = L) :
    Attained d s a b L := by
  obtain ⟨u,hu,hx⟩ := ha.realized hx
  obtain ⟨v,hv,hy⟩ := hb.realized hy
  exact ⟨u,hu,v,hv,by rw [hx,hy,e]⟩

theorem attained_margins :
    Attained .sixth ⟨6,9,1⟩ pa pb 1 ∧
    Attained .diagonal ⟨7,5,2⟩ fa fb 4 ∧
    Attained .quarter ⟨26,9,1⟩ repeaterA repeaterB 14 := by
  refine ⟨attained (x := 36) (y := 37) planeA_exact planeB_exact ?_ ?_ (by norm_num),
    attained (x := 37) (y := 41) forcedA_exact forcedB_exact ?_ ?_ (by norm_num),
    attained (x := 634) (y := 648) repeaterA_exact repeaterB_exact ?_ ?_ (by norm_num)⟩ <;>
    decide +kernel

theorem move {a : Mask Axis} {x y : Site Axis}
    (hx : a.coeff x = 1) (hy : a.coeff y = 0) (k : Frequency Axis) :
    evaluate k (toggle (toggle a x) y) = evaluate k a - phasor k x + phasor k y := by
  have h : y ≠ x := by
    rintro rfl
    exact zero_ne_one (hy.symm.trans hx)
  rw [toggle,map_add,evaluate_single,editSign,toggle_away a h,hy,toggle,map_add,
    evaluate_single,editSign,hx]
  norm_num [sub_eq_add_neg]

theorem moves_preserve {a : Mask Axis} {x y : Site Axis}
    (hx : a.coeff x = 1) (hy : a.coeff y = 0) (hr : x 1 = y 1) :
    power (toggle (toggle a x) y) Mode.sixth.frequency = power a Mode.sixth.frequency := by
  simp only [power,move hx hy,Mode.phase,Mode.index,hr,sub_add_cancel]

def moved (s : Shape) (m i j : ℕ) : Mask Axis :=
  toggle (toggle (sites (pixels s m)) (voxel s i)) (voxel s j)

theorem moved_power {d : Mode} {s : Shape} {m i j : ℕ} {p : Pair} {v : ℤ}
    (ha : computed d s m = p) (hi : i < s.volume) (hj : j < s.volume)
    (hx : m.testBit i = true) (hy : m.testBit j = false)
    (he : d.squared (p + (-phasePair d s i) + phasePair d s j) = v) :
    power (moved s m i j) d.frequency = v := by
  rw [← he]
  apply Mode.power_of_value
  have ex : (sites (pixels s m)).coeff (voxel s i) = 1 := by
    rw [sites_coeff,if_pos ((voxel_pixels hi).mpr hx)]
  have ey : (sites (pixels s m)).coeff (voxel s j) = 0 := by
    rw [sites_coeff,if_neg (mt (voxel_pixels hj).mp (by simp [hy]))]
  rw [moved,move ex ey,computed_amplitude,ha,d.phase,d.phase,d.value_add,d.value_add,
    d.value_neg,sub_eq_add_neg]
  rfl

/-- Moving (2,1) to (0,1) in A or (0,0) to (2,0) in B gives the
same 49 as the clean pair. A diagonal reading separates these edits. -/
theorem two_changes :
    let s : Shape := ⟨6,9,1⟩
    power (moved s pa 8 6) Mode.sixth.frequency = 49 ∧
    power (moved s pb 0 2) Mode.sixth.frequency = 49 ∧
    power (moved s pa 8 6) Mode.diagonal.frequency = 5 ∧
    power (moved s pb 0 2) Mode.diagonal.frequency = 1 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (moved_power (s := ⟨6,9,1⟩) (d := .sixth) (m := pa) (i := 8) (j := 6)
      (p := (0,7)) (v := 49) (by decide +kernel) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel))
  · exact_mod_cast (moved_power (s := ⟨6,9,1⟩) (d := .sixth) (m := pb) (i := 0) (j := 2)
      (p := (5,3)) (v := 49) (by decide +kernel) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel))
  · exact_mod_cast (moved_power (s := ⟨6,9,1⟩) (d := .diagonal) (m := pa) (i := 8) (j := 6)
      (p := (1,0)) (v := 5) (by decide +kernel) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel))
  · exact_mod_cast (moved_power (s := ⟨6,9,1⟩) (d := .diagonal) (m := pb) (i := 0) (j := 2)
      (p := (1,0)) (v := 1) (by decide +kernel) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel))

theorem half_gap {L a b y : ℝ} (h : L ≤ |a-b|) (e : |y-a| < L/2) : |y-a| < |y-b| := by
  have t := abs_sub_le a y b
  rw [abs_sub_comm a y] at t
  linarith

/-- The margin guarantees strict nearest-mask classification with up to
(but excluding) seven reduced power units of measurement error. -/
theorem repeater_tolerance {x y : Site Axis}
    (hx : x ∈ Routing.box (dims ⟨26,9,1⟩)) (hy : y ∈ Routing.box (dims ⟨26,9,1⟩))
    (r : ℝ) :
    let a := power (toggle (sites (pixels ⟨26,9,1⟩ repeaterA)) x) Mode.quarter.frequency
    let b := power (toggle (sites (pixels ⟨26,9,1⟩ repeaterB)) y) Mode.quarter.frequency
    (|r-a| < 7 → |r-a| < |r-b|) ∧ (|r-b| < 7 → |r-b| < |r-a|) := by
  have h := repeater_margin hx hy
  constructor
  · intro e
    exact half_gap h (by norm_num; exact e)
  rw [abs_sub_comm] at h
  intro e
  exact half_gap h (by norm_num; exact e)

end Diffraction.Recovery.Levels

