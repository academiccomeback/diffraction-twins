import Diffraction.Optics.Remove
import Diffraction.Optics.Regions

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Synchronous toggles in the binary and two radix-four words.
The set of differing bit positions shrinks by one when its maximum
is toggled. -/

variable {a b n i j w : ℕ}

theorem rev_xor (h : i < n) (a : ℕ) :
    rev n (a ^^^ bit i) = rev n a ^^^ bit (n-1-i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · rw [rev_at hj,Nat.testBit_xor,Nat.testBit_xor,rev_at hj]
    congr 1
    rw [Bool.eq_iff_iff,test_bit,test_bit]
    omega
  rw [Nat.testBit_xor,Nat.testBit_lt_two_pow (rev_small n (a ^^^ bit i) |>.trans_le
        (Nat.pow_le_pow_right (by decide) (not_lt.mp hj))),
      Nat.testBit_lt_two_pow ((rev_small n a).trans_le
        (Nat.pow_le_pow_right (by decide) (not_lt.mp hj)))]
  have e : (bit (n-1-i)).testBit j = false :=
    Bool.eq_false_iff.mpr fun z => by have := (test_bit _ _).mp z;omega
  rw [e];rfl

theorem spread_bits (n a j : ℕ) :
    (spread n a).testBit j = true ↔ ∃ i < n, a.testBit i = true ∧ 2*i = j := by
  let S := (range n).filter (fun i => a.testBit i)
  have e : spread n a = ∑ k ∈ S.image (fun i => 2*i), 2^k := by
    rw [sum_image]
    · simp only [S,spread,total_sum,bit_eq,sum_filter]
    intro i _ l _ eq
    change 2*i=2*l at eq
    omega
  rw [e,bit_powers,mem_image]
  simp only [S,mem_filter,mem_range,and_assoc]

theorem spread_twice (h : i < n) (a : ℕ) :
    (spread n a).testBit (2*i) = a.testBit i := by
  rw [Bool.eq_iff_iff,spread_bits]
  constructor
  · rintro ⟨j,_,e,eq⟩
    rwa [show i=j by omega]
  exact fun e => ⟨i,h,e,rfl⟩

theorem spread_xor (h : i < n) (a : ℕ) :
    spread n (a ^^^ bit i) = spread n a ^^^ bit (2*i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  by_cases e : 2*i = j
  · subst j
    rw [spread_twice h,spread_twice h,Nat.testBit_xor,
      (test_bit i i).mpr rfl,(test_bit _ _).mpr rfl]
  have z : (bit (2*i)).testBit j = false :=
    Bool.eq_false_iff.mpr fun t => e ((test_bit _ _).mp t)
  rw [z,Bool.xor_false,Bool.eq_iff_iff,spread_bits,spread_bits]
  refine exists_congr fun k => and_congr Iff.rfl ?_
  by_cases p : 2*k = j
  · have no : (bit i).testBit k = false :=
      Bool.eq_false_iff.mpr fun t => by have := (test_bit _ _).mp t;omega
    rw [Nat.testBit_xor,no,Bool.xor_false]
  simp [p]

theorem bit_small (h : i < n) : bit i < 2^n := by
  rw [bit_eq]
  exact Nat.pow_lt_pow_right (by decide) h

def changes (n a b : ℕ) := (range n).filter fun i => a.testBit i ≠ b.testBit i

theorem amount (n a b : ℕ) : (changes n a b).card = wt n a b := by
  have eq (D : Finset ℕ) : D.card = ∑ _j ∈ D, 1 := by simp
  rw [wt_sum,eq,changes,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp_all

theorem chosen : i ∈ changes n a b ↔ i < n ∧ a.testBit i ≠ b.testBit i := by
  simp only [changes,mem_filter,mem_range]

theorem unchanged (ha : a < 2^n) (hb : b < 2^n)
    (z : (changes n a b).card = 0) : a = b := by
  have e := card_eq_zero.mp z
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < n
  · by_contra p
    have := (chosen (n:=n)).mpr ⟨h,p⟩
    simp [e] at this
  have t : (2:ℕ)^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (ha.trans_le t),Nat.testBit_lt_two_pow (hb.trans_le t)]

theorem toggle_diff (e : i ∈ changes n a b) :
    changes n (a ^^^ bit i) b = (changes n a b).erase i := by
  ext k
  rw [chosen,mem_erase,chosen,Nat.testBit_xor]
  by_cases p : i = k
  · subst k
    have g := (chosen.mp e).2
    rw [(test_bit _ _).mpr rfl]
    cases h : a.testBit i <;> cases t : b.testBit i <;> simp_all
  rw [Bool.eq_false_iff.mpr (show (bit i).testBit k ≠ true from fun z => p ((test_bit _ _).mp z)),
    Bool.xor_false,and_iff_right (Ne.symm p)]

end Diffraction.Optics
