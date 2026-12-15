import Diffraction.Optics.Words
import Diffraction.Atlas.Padded

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! All bit counts in a depth-two mask separate into two Hamming
distances. Reversing either layer is an involution on n-bit words. -/

variable {n m i a b : ℕ}

theorem volume_two {s : Shape} (d : s.depth = 2) : s.volume = area s + area s := by
  rw [Shape.volume,d,area,mul_two]

theorem low_small (n a : ℕ) : low n a < 2^n := by
  rw [low,bit_eq];exact Nat.mod_lt _ (by positivity)

theorem high_small (h : a < 2^(n+n)) : high n a < 2^n := by
  rw [high,Nat.shiftRight_eq_div_pow]
  rw [pow_add] at h
  exact Nat.div_lt_of_lt_mul h

theorem rev_small (n a : ℕ) : rev n a < 2^n := marks_small

theorem low_at (h : i < n) (a : ℕ) : (low n a).testBit i = a.testBit i := by
  simp [low,bit_eq,Nat.testBit_mod_two_pow,h]

theorem high_at (n i a : ℕ) : (high n a).testBit i = a.testBit (n+i) :=
  Nat.testBit_shiftRight _

theorem rev_at (h : i < n) (a : ℕ) :
    (rev n a).testBit i = a.testBit (n-1-i) := by
  rw [rev,Bool.eq_iff_iff]
  exact marks_iff.trans (and_iff_right h)

theorem rev_rev (h : a < 2^n) : rev n (rev n a) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i < n
  · rw [rev_at lt,rev_at (show n-1-i<n by omega),show n-1-(n-1-i) = i by omega]
  have e : (2:ℕ)^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow ((rev_small _ _).trans_le e),Nat.testBit_lt_two_pow (h.trans_le e)]

theorem join_layers (n a : ℕ) : join n (low n a) (high n a) = a := by
  rw [join,low,high,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,bit_eq,
    mul_comm,Nat.mod_add_div]

def votes (n a : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, if a.testBit i then f i else 0

theorem reflected_votes (n a : ℕ) (f : ℕ → ℕ) :
    votes n (rev n a) f = votes n a (fun i => f (n-1-i)) := by
  unfold votes
  rw [← sum_range_reflect (fun i => if (rev n a).testBit i then f i else 0)]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [rev_at (show n-1-i < n by omega),show n-1-(n-1-i) = i by omega]

theorem split_votes (n a : ℕ) (f : ℕ → ℕ) :
    votes (n+n) a f = votes n (low n a) f + votes n (high n a) (fun i => f (n+i)) := by
  simp only [votes,high_at,sum_range_add]
  congr 1
  exact sum_congr rfl fun i hi => by rw [low_at (mem_range.mp hi)]

theorem count_eq (n a : ℕ) : mass n a = votes n a (fun _ => 1) := by
  rw [mass,votes,total_sum]
  apply sum_congr rfl
  intro i _
  have p := bit_iff (r:=a) (i:=i)
  have := Nat.and_le_right (n:=a >>> i) (m:=1)
  split
  · exact p.mpr (by assumption)
  · have e : (a >>> i) &&& 1 ≠ 1 := fun e => by apply ‹a.testBit i ≠ true› (p.mp e)
    omega

theorem wt_sum (n a b : ℕ) :
    wt n a b = ∑ i ∈ range n, if a.testBit i = b.testBit i then 0 else 1 := by
  rw [wt,count_eq,votes]
  apply sum_congr rfl
  intro i _
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem wt_rev (n a b : ℕ) :
    wt n (rev n a) (rev n b) = wt n a b := by
  rw [wt_sum,wt_sum,← sum_range_reflect (fun i => if a.testBit i = b.testBit i then 0 else 1)]
  exact sum_congr rfl fun i hi => by rw [rev_at (mem_range.mp hi),rev_at (mem_range.mp hi)]

theorem wt_split (n a b : ℕ) :
    wt (n+n) a b = wt n (low n a) (low n b) + wt n (high n a) (high n b) := by
  simp only [wt_sum,high_at,sum_range_add]
  congr 1
  exact sum_congr rfl fun i hi => by rw [low_at (mem_range.mp hi),low_at (mem_range.mp hi)]

def value (r n a : ℕ) := votes n a (fun i => r^i)

theorem value_two (h : a < 2^n) : value 2 n a = a := by
  rw [value,votes,← sum_filter]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,bit_powers,mem_filter,mem_range]
  exact ⟨And.right,fun e => ⟨small h e,e⟩⟩

theorem value_four (n a : ℕ) : value 4 n a = spread n a := by
  simp only [value,votes,spread,total_sum,bit_eq,pow_mul]
  rfl

end Diffraction.Optics
