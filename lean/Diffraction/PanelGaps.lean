import Diffraction.Tenths
import Diffraction.FaultCone

/-! Interference terms on a 3 by 3 finite panel. Each value is four
times the real part of the edit phasor times the conjugate clean field.
All sums, residue checks and lower bounds are exact. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Twelfth.Tenths
open Enumeration.Manifest Enumeration.Grid Recovery Finset AddMonoidAlgebra Copies
open scoped Real ComplexConjugate

def nine := panel 3 3

def record (b d : Bool) (t : ℤ) : Coef :=
  ∑ r ∈ nine, ∑ y ∈ pixels frame (side b),
    cosine (t - (shift r + y) (axis d))

theorem projection_sum (b d : Bool) (x : Site Axis) :
    4 * (phasor (ray d) x * conj (evaluate (ray d) (pattern nine b))).re =
      val (record b d (x (axis d))) := by
  have h : evaluate (ray d) (pattern nine b) =
      ∑ r ∈ nine, ∑ y ∈ pixels frame (side b), phasor (ray d) (shift r + y) := by
    simp only [pattern,map_sum,map_mul,evaluate_single,Complex.ofReal_one,one_mul,
      motif,evaluate_sites,mul_sum,phasor_add]
  rw [h]
  simp only [map_sum,mul_sum,Complex.re_sum,term,record,val_sum]

theorem periodic (b d : Bool) (t : ℤ) : record b d (t%10) = record b d t := by
  unfold record
  refine sum_congr rfl (fun r _ => sum_congr rfl (fun y _ => ?_))
  unfold cosine
  rw [Int.emod_sub_emod]

def lookup (b d : Bool) : List Coef :=
  if d then
    if b then
      [(6,6),(-21,-15),(-54,-24),(-66,-24),(-39,-21),
       (-6,-6),(21,15),(54,24),(66,24),(39,21)]
    else
      [(-39,-21),(-6,-6),(21,15),(54,24),(66,24),
       (39,21),(6,6),(-21,-15),(-54,-24),(-66,-24)]
  else
    [(-132,-54),(-63,-39),(3,3),(72,42),(138,54),
     (132,54),(63,39),(-3,-3),(-72,-42),(-138,-54)]

def entry (b d : Bool) (t : ℤ) := (lookup b d)[(t%10).toNat]?.getD (0,0)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem rows (b d : Bool) :
    (List.range 10).all (fun i => decide (record b d ↑i = entry b d ↑i)) = true := by
  cases b <;> cases d <;> decide +kernel

theorem entry_correct (b d : Bool) (t : ℤ) : record b d t = entry b d t := by
  have h : (t%10).toNat < 10 := by omega
  have e := of_decide_eq_true (List.all_eq_true.mp (rows b d) _ (List.mem_range.mpr h))
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),periodic] at e
  simpa only [entry,Int.emod_emod] using e

def big (c : Coef) : Bool :=
  decide (18000 ≤ 1000*c.1 + (if 0 ≤ c.2 then 2236 else 2237)*c.2)

theorem big_sound {c : Coef} (h : big c = true) : 18 ≤ val c := by
  have a : 2.236 < √5 := by rw [Real.lt_sqrt (by norm_num)];norm_num
  have b : √5 < 2.237 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num
  unfold val
  have e := of_decide_eq_true h
  split at e
  next h =>
    have p : (18000:ℝ) ≤ 1000*c.1 + 2236*c.2 := by exact_mod_cast e
    have q : (0:ℝ) ≤ c.2 := by exact_mod_cast h
    linarith only [p,mul_le_mul_of_nonneg_right a.le q]
  next h =>
    have p : (18000:ℝ) ≤ 1000*c.1 + 2237*c.2 := by exact_mod_cast e
    have q : (c.2:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
    linarith only [p,mul_le_mul_of_nonpos_right b.le q]

def slot (b d : Bool) (x i : ℤ) := entry b d (12*i+x)

def difference_ok (b d : Bool) (x i j : ℤ) :=
  big (slot b d x i - slot b d x j) || big (slot b d x j - slot b d x i)

theorem tests (b d : Bool) :
    (List.range (if d then 9 else 6)).all (fun x =>
      (List.range 3).all (fun i => (List.range 3).all (fun j =>
        decide (i = j) || difference_ok b d x i j))) = true := by
  cases b <;> cases d <;> decide +kernel

theorem slot_separation (b d : Bool) {x i j : ℤ} (hx : 0 ≤ x)
    (hl : x < if d then 9 else 6) (hi : 0 ≤ i ∧ i < 3) (hj : 0 ≤ j ∧ j < 3)
    (ne : i ≠ j) : 18 ≤ |val (slot b d x i) - val (slot b d x j)| := by
  have h0 : x.toNat < if d then 9 else 6 := by
    cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at hl ⊢ <;> omega
  have e := List.all_eq_true.mp (tests b d) _ (List.mem_range.mpr h0)
  have f := List.all_eq_true.mp e i.toNat (List.mem_range.mpr (by omega))
  have g := List.all_eq_true.mp f j.toNat (List.mem_range.mpr (by omega))
  have hn : i.toNat ≠ j.toNat := by omega
  simp only [Bool.or_eq_true,decide_eq_true_eq,hn,false_or,difference_ok,
    Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hi.1,Int.toNat_of_nonneg hj.1] at g
  rcases g with g|g
  · have h := big_sound g
    rw [val_sub] at h
    exact h.trans (le_abs_self _)
  have h := big_sound g
  rw [val_sub] at h
  rw [abs_sub_comm]
  exact h.trans (le_abs_self _)

end Diffraction.Twelfth.Tenths
