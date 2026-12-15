import Diffraction.Twelfth.Decision
import Diffraction.Recovery.Periodic

/-! Four reduced powers from the two axes and two diagonals.
The integer-grid representation 11/12 is used for -1/12. This proves
a separation in the thin-screen model only. -/
set_option autoImplicit false
namespace Diffraction.Twelfth
open Enumeration.Manifest Enumeration.Grid Recovery Finset
open scoped Real
namespace Four

theorem diagonal (m : Recovery.Mask Axis) :
    power m (frequency 13) = power m ![1/12,1/12,0] ∧
    power m (frequency 133) = power m ![1/12,-1/12,0] := by
  have h : frequency 133 = fun i => (![1/12,-1/12,0] : Frequency Axis) i +
      ((![0,1,0] : Site Axis) i : ℝ) := by
    funext i
    fin_cases i <;> norm_num [frequency]
  rw [h,power_periodic]
  norm_num [frequency]

def up (t : ℕ) := code 13 ((-4,-3),(1,6)) ((1,-3),(-6,0)) t
def down (t : ℕ) := code 133 ((5,4),(-2,1)) ((3,1),(-7,-2)) t

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem bases :
    raw 13 pa = ((-4,-3),(1,6)) ∧ raw 13 pb = ((1,-3),(-6,0)) ∧
    raw 133 pa = ((5,4),(-2,1)) ∧ raw 133 pb = ((3,1),(-7,-2)) := by decide +kernel

theorem up_exact {t : ℕ} (ht : t < 109) : reading 13 t = value (up t) := by
  rw [reading_eq ht,bases.1,bases.2.1]
  rfl

theorem down_exact {t : ℕ} (ht : t < 109) : reading 133 t = value (down t) := by
  rw [reading_eq ht,bases.2.2.1,bases.2.2.2]
  rfl

def delta : Level := (-1,1)
noncomputable def margin : ℝ := √3 - 1

theorem val_delta : value delta = margin := by
  norm_num [value,delta,margin]
  ring

def far4 (x y : Level) : Bool :=
  nonnegative (x-y-delta) || nonnegative (y-x-delta)

theorem far4_sound {x y : Level} (h : far4 x y = true) : margin ≤ |value x-value y| := by
  rcases Bool.or_eq_true_iff.mp h with a|a
  · have he := nonnegative_sound a
    rw [value_sub,val_delta,value_sub,sub_nonneg] at he
    exact he.trans (le_abs_self _)
  have he := nonnegative_sound a
  rw [value_sub,val_delta,value_sub,sub_nonneg] at he
  rw [abs_sub_comm]
  exact he.trans (le_abs_self _)

def apart4 (i j : ℕ) :=
  (far4 (horizontal i) (horizontal j) || far4 (vertical i) (vertical j)) ||
  (far4 (up i) (up j) || far4 (down i) (down j))

def row4 (i : ℕ) : Bool := (List.range i).all (apart4 i)

theorem check : (List.range 109).all row4 = true := by decide +kernel

noncomputable def dist4 (i j : ℕ) := max (distance 1 12 i j) (distance 13 133 i j)

theorem lower {i j : ℕ} (hi : i < 109) (hj : j < i) : margin ≤ dist4 i j := by
  have e := List.all_eq_true.mp check i (List.mem_range.mpr hi)
  have a := List.all_eq_true.mp e j (List.mem_range.mpr hj)
  have hj' := hj.trans hi
  rw [dist4,distance,distance,horizontal_exact hi,horizontal_exact hj',
    vertical_exact hi,vertical_exact hj',up_exact hi,up_exact hj',down_exact hi,down_exact hj']
  simp only [apart4,Bool.or_eq_true] at a
  rcases a with (a|a)|(a|a)
  · exact le_max_of_le_left (le_max_of_le_left (far4_sound a))
  · exact le_max_of_le_left (le_max_of_le_right (far4_sound a))
  · exact le_max_of_le_right (le_max_of_le_left (far4_sound a))
  exact le_max_of_le_right (le_max_of_le_right (far4_sound a))

theorem separation {i j : ℕ} (hi : i < 109) (hj : j < 109) (hne : i ≠ j) :
    margin ≤ dist4 i j := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [dist4,distance,distance,abs_sub_comm (reading 1 i),abs_sub_comm (reading 12 i),
      abs_sub_comm (reading 13 i),abs_sub_comm (reading 133 i)]
    exact lower hj h
  exact lower hi h

theorem more_than_double : 2 * gap < margin := by
  unfold margin
  have lo : 1.73205 < √3 := by rw [Real.lt_sqrt (by norm_num)];norm_num
  linarith only [lo,gap_range.2]

theorem closest4 : dist4 15 16 = margin := by
  have e : horizontal 15 = (145,72) ∧ horizontal 16 = (149,70) ∧
      vertical 15 = vertical 16 ∧ up 15 = (36,9) ∧ up 16 = (32,11) ∧
      down 15 = (33,6) ∧ down 16 = (32,7) := by decide +kernel
  have h := separation (by decide : 15 < 109) (by decide : 16 < 109) (by decide)
  refine le_antisymm ?_ h
  obtain ⟨u,v,w,x,y,p,q⟩ := e
  have a : 1.73 < √3 ∧ √3 < 1.74 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)];norm_num
    rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num
  have hi : 15 < 109 := by decide
  have hj : 16 < 109 := by decide
  rw [dist4,distance,distance,horizontal_exact hi,horizontal_exact hj,
    vertical_exact hi,vertical_exact hj,up_exact hi,up_exact hj,down_exact hi,down_exact hj,
    u,v,w,x,y,p,q]
  norm_num [value,margin,max_le_iff,abs_le]
  all_goals repeat' first | constructor | linarith

theorem unique {i j : ℕ} (hi : i < 109) (hj : j < 109) (z w : Report)
    (a : max (error (report 1 12 i) z) (error (report 13 133 i) w) < margin / 2)
    (b : max (error (report 1 12 j) z) (error (report 13 133 j) w) < margin / 2) : i = j := by
  by_contra ne
  have h := separation hi hj ne
  apply (not_lt.mpr h)
  apply max_lt
  · have t := triangle (report 1 12 i) z (report 1 12 j)
    rw [symmetry z] at t
    exact t.trans_lt (by linarith only [(max_lt_iff.mp a).1,(max_lt_iff.mp b).1])
  have t := triangle (report 13 133 i) w (report 13 133 j)
  rw [symmetry w] at t
  exact t.trans_lt (by linarith only [(max_lt_iff.mp a).2,(max_lt_iff.mp b).2])

end Four
end Diffraction.Twelfth
