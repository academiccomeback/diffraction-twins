import Diffraction.Twelfth.Comparison
import Diffraction.Twelfth.Readout

set_option autoImplicit false
namespace Diffraction.Twelfth
open Enumeration.Manifest Enumeration.Grid Recovery Finset
open scoped Real

/-! Two unreferenced axis samples recover the entire one-edit label.
The two positions in the frequency plane are (1/12,0) and (0,1/12).
A pair of exact powers is compared in the maximum norm. -/

def horizontal (t : ℕ) := code 1 ((0,0),(10,8)) ((0,0),(10,8)) t
def vertical (t : ℕ) := code 12 ((1,-2),(7,4)) ((-4,-8),(5,4)) t

theorem frequencies :
    frequency 1 = ![1/12,0,0] ∧ frequency 12 = ![0,1/12,0] := by
  norm_num [frequency]

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem base :
    raw 1 pa = ((0,0),(10,8)) ∧ raw 1 pb = ((0,0),(10,8)) ∧
    raw 12 pa = ((1,-2),(7,4)) ∧ raw 12 pb = ((-4,-8),(5,4)) := by decide +kernel

theorem horizontal_exact {t : ℕ} (ht : t < 109) : reading 1 t = value (horizontal t) := by
  rw [reading_eq ht,base.1,base.2.1]
  rfl

theorem vertical_exact {t : ℕ} (ht : t < 109) : reading 12 t = value (vertical t) := by
  rw [reading_eq ht,base.2.2.1,base.2.2.2]
  rfl

def apart (i j : ℕ) : Bool :=
  far (horizontal i) (horizontal j) || far (vertical i) (vertical j)

def checked (i : ℕ) : Bool := (List.range i).all (fun j => apart i j)

theorem check_rows : (List.range 109).all checked = true := by decide +kernel

noncomputable def distance (c d i j : ℕ) : ℝ :=
  max |reading c i - reading c j| |reading d i - reading d j|

theorem ordered {i j : ℕ} (hi : i < 109) (hj : j < i) : gap ≤ distance 1 12 i j := by
  have ok := List.all_eq_true.mp check_rows i (List.mem_range.mpr hi)
  have h := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  have hj' := lt_trans hj hi
  rw [distance,horizontal_exact hi,horizontal_exact hj',vertical_exact hi,vertical_exact hj']
  rcases Bool.or_eq_true_iff.mp h with a|b
  · exact le_max_of_le_left (far_sound a)
  exact le_max_of_le_right (far_sound b)

theorem separated {i j : ℕ} (hi : i < 109) (hj : j < 109) (ne : i ≠ j) :
    gap ≤ distance 1 12 i j := by
  rcases lt_or_gt_of_ne ne with a|a
  · rw [distance,abs_sub_comm (reading 1 i),abs_sub_comm (reading 12 i)]
    exact ordered hj a
  exact ordered hi a

/-- Toggles at sites 14 and 20 on circuit A attain the bound. -/
theorem closest : distance 1 12 15 21 = gap := by
  have v : horizontal 15 = horizontal 21 ∧ vertical 15 = (55,10) ∧ vertical 21 = (64,5) :=
    by decide +kernel
  rw [distance,horizontal_exact (by decide : 15 < 109),horizontal_exact (by decide : 21 < 109),
    vertical_exact (by decide : 15 < 109),vertical_exact (by decide : 21 < 109),
    v.1,sub_self,abs_zero,v.2.1,v.2.2,max_eq_right (abs_nonneg _)]
  have e : value (55,10) - value (64,5) = -gap := by
    norm_num [value,gap]
    ring
  rw [e, abs_neg, abs_of_pos gap_pos]

end Diffraction.Twelfth
