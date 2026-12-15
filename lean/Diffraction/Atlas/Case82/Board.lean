import Diffraction.Atlas.Case82.Sheet
import Diffraction.Atlas.Padded

/-!
# Peeling the 6 × 4 × 3 box from both x faces

The order of the six columns is (0,5), (1,4), (2,3). In each pair
the second column has its y,z indexing reversed. This is a bijective
coding of the physical board. The sum of the three edit costs gives
exactly the original Hamming distance.
-/

set_option autoImplicit false
namespace Diffraction.Atlas.Case82
open Finset
open Enumeration.Manifest

abbrev shape : Shape := ⟨6,4,3⟩

structure Six where
  rim : Duo
  mid : Duo
  core : Duo
  deriving DecidableEq

def Duo.swap (p : Duo) : Duo := ⟨p.b,p.a⟩
def Six.swap (p : Six) : Six := ⟨p.rim.swap,p.mid.swap,p.core.swap⟩

def Six.Small (p : Six) := p.rim.Small ∧ p.mid.Small ∧ p.core.Small

def Six.profile (p : Six) : Six := ⟨pops p.rim,pops p.mid,pops p.core⟩

def Six.dist (p q : Six) := cost p.rim q.rim + cost p.mid q.mid + cost p.core q.core

def strip (m x : ℕ) := marks 12 fun i => m.testBit (x+6*i)
def flip (a : ℕ) := marks 12 fun i => a.testBit (11-i)

def boardOf (m : ℕ) : Six :=
  ⟨⟨strip m 0,flip (strip m 5)⟩,
   ⟨strip m 1,flip (strip m 4)⟩,
   ⟨strip m 2,flip (strip m 3)⟩⟩

def Six.col (p : Six) (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => p.rim.a
  | 1 => p.mid.a
  | 2 => p.core.a
  | 3 => r p.core.b
  | 4 => r p.mid.b
  | _ => r p.rim.b

def Six.encode (p : Six) := marks 72 fun i => (p.col flip (i%6)).testBit (i/6)

theorem strip_lt (m x : ℕ) : strip m x < 4096 := marks_small (n := 12)
theorem flip_lt (a : ℕ) : flip a < 4096 := marks_small (n := 12)

theorem board_small (m : ℕ) : (boardOf m).Small :=
  ⟨⟨strip_lt _ _,flip_lt _⟩,⟨strip_lt _ _,flip_lt _⟩,strip_lt _ _,flip_lt _⟩

theorem strip_test (m x : ℕ) {i : ℕ} (hi : i < 12) :
    (strip m x).testBit i = m.testBit (x+6*i) := by
  exact Bool.eq_iff_iff.mpr (marks_iff.trans (and_iff_right hi))

theorem flip_test (a : ℕ) {i : ℕ} (hi : i < 12) :
    (flip a).testBit i = a.testBit (11-i) := by
  exact Bool.eq_iff_iff.mpr (marks_iff.trans (and_iff_right hi))

theorem flip_flip {a : ℕ} (ha : a < 4096) : flip (flip a) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · rw [flip_test _ hi,flip_test _ (by omega),show 11-(11-i)=i by omega]
  have h1 := mt (Atlas.small (n:=12) (flip_lt (flip a)) (j:=i)) hi
  have h2 := mt (Atlas.small (n:=12) ha (j:=i)) hi
  rw [Bool.eq_false_iff.mpr h1,Bool.eq_false_iff.mpr h2]

theorem six {x : ℕ} (hx : x < 6) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega

theorem columns (m : ℕ) {x : ℕ} (hx : x < 6) :
    (boardOf m).col flip x = strip m x := by
  rcases six hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [boardOf,Six.col,flip_flip (strip_lt _ _)]

theorem back_columns (m : ℕ) {x : ℕ} (hx : x < 6) :
    (boardOf m).swap.col flip x = flip (strip m (5-x)) := by
  rcases six hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem encode_board {m : ℕ} (hm : m < 2^72) : (boardOf m).encode = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Six.encode,marks_iff]
  by_cases hi : i < 72
  · rw [and_iff_right hi,columns m (by omega),strip_test _ _ (by omega),Nat.mod_add_div]
  have h := mt (Atlas.small hm (j:=i)) hi
  simp [hi,h]

def unit (m i : ℕ) := if m.testBit i then 1 else 0

theorem mass_sum (n m : ℕ) : mass n m = ∑ i ∈ range n, unit m i := by
  induction n with
  | zero => simp [mass,total]
  | succ n ih => rw [mass_step,ih,sum_range_succ]; rfl

theorem flip_mass (m : ℕ) : mass 12 (flip m) = mass 12 m := by
  rw [mass_sum,mass_sum,← sum_range_reflect (unit m)]
  refine sum_congr rfl fun i hi => ?_
  rw [unit,unit,flip_test _ (mem_range.mp hi)]

theorem flip_xor_mass (m b : ℕ) : mass 12 (flip m ^^^ flip b) = mass 12 (m ^^^ b) := by
  rw [mass_sum,mass_sum,← sum_range_reflect (unit (m ^^^ b))]
  refine sum_congr rfl fun i hi => ?_
  rw [unit,unit,Nat.testBit_xor,Nat.testBit_xor,flip_test _ (mem_range.mp hi),
    flip_test _ (mem_range.mp hi)]

theorem by_x (g : ℕ → ℕ) :
    (∑ k ∈ range 72, g k) = ∑ i ∈ range 6, ∑ j ∈ range 12, g (i+6*j) := by
  rw [← sum_product' (range 6) (range 12) (fun i j => g (i+6*j))]
  refine sum_bij' (fun k _ => (k%6,k/6)) (fun p _ => p.1+6*p.2) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range,mem_product] at *
    omega
  · rintro ⟨i,j⟩ hp
    simp only [mem_range,mem_product] at *
    omega
  · exact fun i _ => Nat.mod_add_div i 6
  · rintro ⟨i,j⟩ hp
    simp only [mem_product,mem_range] at hp
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  intro i _
  exact congrArg g (Nat.mod_add_div i 6).symm

theorem dist_board (m b : ℕ) : (boardOf m).dist (boardOf b) = mass 72 (m ^^^ b) := by
  have e (x : ℕ) :
      ∑ j ∈ range 12, unit (m ^^^ b) (x+6*j) = mass 12 (strip m x ^^^ strip b x) := by
    rw [mass_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [unit,unit,Nat.testBit_xor,Nat.testBit_xor,strip_test _ _ (mem_range.mp hj),
      strip_test _ _ (mem_range.mp hj)]
  rw [mass_sum,by_x]
  simp only [Six.dist,cost,boardOf,flip_xor_mass,e]
  norm_num [sum_range_succ]
  omega

end Diffraction.Atlas.Case82

