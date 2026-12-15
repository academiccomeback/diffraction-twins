import Diffraction.Optics.Digits
import Diffraction.Optics.Quotient

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! A small edit budget can be tested by successively clearing a set
bit. Only strict descent of the support is used. At a partial multiplier
the paid cost is the distance on a low prefix. -/

variable {n k i a b p x : ℕ}

theorem clears (ha : a < 2^n) (nz : a ≠ 0) : mass n (a &&& (a-1)) < mass n a := by
  let s : Shape := ⟨n,1,1⟩
  have u : s.volume = n := by simp [s,Shape.volume]
  have lt : a &&& (a-1) < a := Nat.and_le_right.trans_lt (by omega)
  rw [← u] at ha ⊢
  rw [mass_ok,mass_ok]
  apply card_lt_card
  refine ⟨fun q h => (in_and.mp h).1,?_⟩
  intro sub
  have eq := Subset.antisymm (show pixels s (a &&& (a-1)) ⊆ pixels s a from
    fun q h => (in_and.mp h).1) sub
  exact lt.ne (pixels_inj (lt.trans ha) ha eq)

theorem thin_ok (ha : a < 2^n) (h : mass n a ≤ k) : thin k a = true := by
  induction k generalizing a with
  | zero =>
    have z : a = 0 := by
      by_contra ne
      have := clears ha ne
      omega
    simp [thin,z]
  | succ k ih =>
    by_cases z : a = 0
    · simp [thin,z]
    have t := clears ha z
    have small : a &&& (a-1) < 2^n := Nat.and_le_left.trans_lt ha
    rw [thin,Bool.or_eq_true]
    exact .inr (ih small (by omega))

theorem mass_sum (n a : ℕ) : mass n a = ∑ i ∈ range n, bval a i :=
  total_sum _ _

theorem wt_step (i a b : ℕ) :
    wt (i+1) a b = wt i a b + bval (a ^^^ b) i := by
  rw [wt,wt,mass_sum,mass_sum,sum_range_succ]

theorem wt_more (h : i ≤ n) (a b : ℕ) : wt i a b ≤ wt n a b := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [wt_step];omega

theorem tail_cost (i n a b : ℕ) :
    wt (i+n) a b = wt i a b + mass n ((a ^^^ b) >>> i) := by
  simp only [wt,mass_sum,sum_range_add,bval,high_eq]

theorem tail_bound (h : a < 2^(i+n)) : a >>> i < 2^n := by
  rw [Nat.shiftRight_eq_div_pow]
  rw [pow_add] at h
  exact Nat.div_lt_of_lt_mul h

theorem payment (h : wt (i+1+n) a x ≤ wt i a x + k) :
    bval (a ^^^ x) i ≤ k ∧
    wt (i+1+n) a x ≤ wt (i+1) a x + (k-bval (a ^^^ x) i) := by
  have e := wt_more (show i+1 ≤ i+1+n by omega) a x
  rw [wt_step] at e ⊢
  omega

theorem product_prefix (r t i : ℕ) :
    (r*low (i+1) t).testBit i = (r*t).testBit i := by
  have eq : low (i+1) (r*low (i+1) t) = low (i+1) (r*t) := by
    simp only [low,Nat.mul_mod_mod]
  conv => lhs; rw [← low_at (Nat.lt_succ_self i),eq,low_at (Nat.lt_succ_self i)]

theorem edit_digit (r t i x : ℕ) :
    ((((r*low (i+1) t) ^^^ x) >>> i) &&& 1) = bval ((r*t) ^^^ x) i := by
  change bval _ i = _
  rw [bval_eq,bval_eq,Nat.testBit_xor,Nat.testBit_xor,product_prefix]

theorem within (h : a < 2^(i+n)) (e : x < 2^(i+n))
    (cost : wt (i+n) a x ≤ wt i a x + k) :
    thin k ((a ^^^ x) >>> i) = true := by
  rw [tail_cost] at cost
  exact thin_ok (tail_bound (Nat.xor_lt_two_pow h e)) (by omega)

end Diffraction.Optics
