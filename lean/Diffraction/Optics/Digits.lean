import Diffraction.Optics.Layers
import Diffraction.Optics.Reconstruct

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Endpoint decomposition of a word, its reflected evaluations and
its Hamming distance. Digits are numbered from zero throughout. -/

variable {a b n i j : ℕ}

def bval (a i : ℕ) := (a >>> i) &&& 1

theorem bval_eq (a i : ℕ) : bval a i = (a.testBit i).toNat := by
  rw [bval,Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a/2^i) with h | h <;> rw [h] <;> rfl

theorem bval_le (a i : ℕ) : bval a i ≤ 1 := by
  rw [bval_eq]
  cases a.testBit i <;> decide

theorem hd_eq (a : ℕ) : bval a 0 = a &&& 1 := by simp [bval]

theorem tl_small (h : a < 2^(n+1)) : a >>> 1 < 2^n := by
  rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by decide)]
  rwa [pow_succ] at h

theorem last_le (h : a < 2^(n+1)) : a >>> n ≤ 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  rw [pow_succ] at h
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul h)

theorem last_eq (h : a < 2^(n+1)) : bval a n = a >>> n := by
  rw [bval,Nat.and_one_is_mod,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (last_le h))]

theorem high_eq (a i j : ℕ) : (a >>> i) >>> j = a >>> (i+j) := by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul,pow_add]

theorem both (a n : ℕ) : (a >>> 1) >>> (n+1) = a >>> (n+2) := by
  rw [high_eq,show 1+(n+1) = n+2 by omega]

theorem shift_eq (a i j : ℕ) : (a <<< i) <<< j = a <<< (i+j) := by
  simp only [Nat.shiftLeft_eq,pow_add,mul_assoc]

theorem bmid (a n : ℕ) : middle n a = low n (a >>> 1) := rfl

theorem wt_digits (n a b : ℕ) :
    wt n a b = ∑ i ∈ range n, (bval a i ^^^ bval b i) := by
  rw [wt_sum]
  apply sum_congr rfl
  intro i _
  rw [bval_eq,bval_eq]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem wt_low (n a b : ℕ) :
    wt (n+1) a b = ((a &&& 1) ^^^ (b &&& 1)) + wt n (a >>> 1) (b >>> 1) := by
  simp only [wt_digits]
  rw [sum_range_succ',hd_eq,hd_eq,add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by simp only [bval,high_eq,add_comm i 1]

theorem wt_high (ha : a < 2^(n+1)) (hb : b < 2^(n+1)) :
    wt (n+1) a b = wt n (low n a) (low n b) + ((a >>> n) ^^^ (b >>> n)) := by
  simp only [wt_digits]
  rw [sum_range_succ,last_eq ha,last_eq hb]
  congr 1
  exact sum_congr rfl fun i h => by
    simp only [bval_eq,low_at (mem_range.mp h)]

theorem wt_pair (ha : a < 2^(n+2)) (hb : b < 2^(n+2)) :
    wt (n+2) a b = toll n a (b &&& 1) (b >>> (n+1)) + wt n (middle n a) (middle n b) := by
  rw [wt_low,wt_high (tl_small ha) (tl_small hb),high_eq,high_eq,
    show 1+n = n+1 by omega,toll,bmid,bmid]
  omega

theorem word_low (a : ℕ) : a = (a &&& 1) + 2*(a >>> 1) := by
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,pow_one,Nat.mod_add_div]

theorem word_high (n a : ℕ) : a = low n a + (a >>> n) * 2^n := by
  rw [low,bit_eq,Nat.shiftRight_eq_div_pow,mul_comm,Nat.mod_add_div]

theorem word_pair (n a : ℕ) :
    a = (a &&& 1) + 2*middle n a + (a >>> (n+1))*2^(n+1) := by
  have eq := word_high n (a >>> 1)
  rw [high_eq,show 1+n=n+1 by omega] at eq
  rw [bmid,pow_succ]
  nlinarith only [word_low a,eq]

theorem value_sum (r n a : ℕ) :
    value r n a = ∑ i ∈ range n, bval a i * r^i := by
  rw [value,votes]
  refine sum_congr rfl fun i _ => ?_
  rw [bval_eq]
  cases a.testBit i <;> simp

theorem value_low (r n a : ℕ) :
    value r (n+1) a = (a &&& 1) + r * value r n (a >>> 1) := by
  rw [value_sum,value_sum,sum_range_succ',hd_eq,pow_zero,mul_one,add_comm,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [bval,bval,high_eq,add_comm 1 i,pow_succ];ring

theorem value_high (h : a < 2^(n+1)) (r : ℕ) :
    value r (n+1) a = value r n (low n a) + (a >>> n) * r^n := by
  rw [value_sum,value_sum,sum_range_succ,last_eq h]
  congr 1
  exact sum_congr rfl fun i hi => by simp only [bval_eq,low_at (mem_range.mp hi)]

end Diffraction.Optics
