import Diffraction.Optics.Digits
import Diffraction.Optics.Pairing

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Recurrences in both reading directions. A high zero on one side
becomes a low zero on the opposite reading, costing one factor of four. -/

variable {a n : ℕ}

theorem value_reflect (r n a : ℕ) :
    value r n (rev n a) = ∑ i ∈ range n, bval a i * r^(n-1-i) := by
  rw [value,reflected_votes,votes]
  refine sum_congr rfl fun i _ => ?_
  rw [bval_eq]
  cases a.testBit i <;> simp

theorem mirror_low (r n a : ℕ) :
    value r (n+1) (rev (n+1) a) =
      value r n (rev n (a >>> 1)) + (a &&& 1) * r^n := by
  rw [value_reflect,value_reflect,sum_range_succ',hd_eq,Nat.add_sub_cancel,Nat.sub_zero]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [bval,bval,high_eq,add_comm 1 i,show n-(i+1) = n-1-i by omega]

theorem mirror_high (h : a < 2^(n+1)) (r : ℕ) :
    value r (n+1) (rev (n+1) a) =
      (a >>> n) + r * value r n (rev n (low n a)) := by
  rw [value_reflect,value_reflect,sum_range_succ,last_eq h,Nat.add_sub_cancel,
    Nat.sub_self,pow_zero,mul_one,add_comm,mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have v := mem_range.mp hi
  rw [show n-i=n-1-i+1 by omega,pow_succ,bval_eq,bval_eq,
    low_at v]
  ring

theorem forward_pair (h : a < 2^(n+2)) :
    spread (n+2) a = (a &&& 1) + 4*spread n (middle n a) + (a >>> (n+1))*4^(n+1) := by
  rw [← value_four,← value_four,bmid,value_low,value_high (tl_small h),high_eq,
    show 1+n = n+1 by omega,pow_succ]
  ring

theorem backward_pair (h : a < 2^(n+2)) :
    spread (n+2) (rev (n+2) a) =
      (a >>> (n+1)) + 4*spread n (rev n (middle n a)) + (a &&& 1)*4^(n+1) := by
  rw [← value_four,← value_four,bmid,mirror_low,mirror_high (tl_small h),high_eq,
    show 1+n = n+1 by omega]

theorem outer_digit (h : a < 2^(n+1)) :
    profile (n+1) a % 4 = (a &&& 1)*(a >>> n) := by
  have x := last_le h
  have y : a &&& 1 ≤ 1 := by rw [← hd_eq];exact bval_le _ _
  have small : (a &&& 1)*(a >>> n) < 4 :=
    lt_of_le_of_lt (Nat.mul_le_mul y x) (by decide)
  rw [profile,← value_four,← value_four,value_low,mirror_high h]
  rw [Nat.mul_mod,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    ← Nat.mul_mod,Nat.mod_eq_of_lt small]

theorem drop_low (n a : ℕ) (z : a &&& 1 = 0) :
    profile (n+1) a = 4 * profile n (a >>> 1) := by
  simp only [profile,← value_four]
  rw [value_low,mirror_low,z]
  ring

theorem drop_high (h : a < 2^(n+1)) (z : a >>> n = 0) :
    profile (n+1) a = 4 * profile n (low n a) := by
  simp only [profile,← value_four]
  rw [value_high h,mirror_high h,z]
  ring

end Diffraction.Optics
