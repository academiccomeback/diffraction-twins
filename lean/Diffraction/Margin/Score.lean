import Diffraction.Margin.Digits

set_option autoImplicit false
noncomputable section
namespace Diffraction.Margin
open Returns General AddMonoidAlgebra Finset
open scoped Pointwise


/-! Lower bounds from two bit planes. A remainder modulo 63 is always
a lower bound for the count it represents, including after wraparound. -/

def bits (x : ℕ) := (range 93).filter (fun i => x.testBit (6*i) = true)

theorem spike (A : Finset ℕ) (j : ℕ) :
    (∑ i ∈ A, 2^(6*i) : ℕ).testBit j = true ↔ ∃ i ∈ A, 6*i = j := by
  have e := test_bit_sum (A.image (fun i => 6*i)) j
  rw [sum_image (by intro x _ y _ h;dsimp at h;omega),mem_image] at e
  exact e

set_option maxRecDepth 8192 in
theorem repunit : units = ∑ i ∈ range 93, 2^(6*i) := by decide +kernel

theorem pick_bits (x : ℕ) : x &&& units = ∑ i ∈ bits x, 2^(6*i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true,repunit,spike,spike]
  constructor
  · rintro ⟨p,i,m,rfl⟩
    exact ⟨i,mem_filter.mpr ⟨m,p⟩,rfl⟩
  rintro ⟨i,m,rfl⟩
  exact ⟨(mem_filter.mp m).2,i,(mem_filter.mp m).1,rfl⟩

theorem unit_count (F : Finset ℕ) :
    (∑ i ∈ F, 2^(6*i)) % 63 ≤ F.card := by
  have one (i : ℕ) : 2^(6*i) % 63 = 1 := by
    induction i with
    | zero => decide
    | succ n ih => rw [mul_add,mul_one,pow_add,Nat.mul_mod,ih];decide
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F h ih =>
    rw [card_insert_of_notMem h,sum_insert h,Nat.add_mod,one]
    exact le_trans (Nat.mod_le _ _) (by omega)

def secondOnly (x : ℕ) := (x/2) ^^^ (x &&& (x/2))

theorem score_mask (x y : ℕ) :
    score x y ≤ (bits (x ^^^ y)).card + 4 * (bits (secondOnly (x ^^^ y))).card := by
  let z := x ^^^ y
  have e : ((z/2) &&& units) ^^^ ((z &&& units) &&& ((z/2) &&& units)) =
      secondOnly z &&& units := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [secondOnly,Nat.testBit_xor,Nat.testBit_and]
    cases units.testBit j <;> simp
  unfold score
  dsimp only
  rw [e,pick_bits,pick_bits]
  exact Nat.add_le_add (unit_count _) (Nat.mul_le_mul_left _ (unit_count _))

theorem cost_bits (a b : ℕ) :
    let p := a.testBit 0 ^^ b.testBit 0
    let q := a.testBit 1 ^^ b.testBit 1
    (if p then (1:ℤ) else 0) + 4 * (if q ^^ (p && q) then (1:ℤ) else 0) ≤
      ((a:ℤ)-b)^2 := by
  dsimp only
  by_cases h : a = b
  · simp [h]
  have one : 1 ≤ ((a:ℤ)-b)^2 := by
    rcases lt_or_gt_of_ne h with u|u
    · have : (a:ℤ)+1 ≤ b := by omega
      nlinarith
    · have : (b:ℤ)+1 ≤ a := by omega
      nlinarith
  cases e : a.testBit 0 <;> cases f : b.testBit 0 <;>
    simp [one] <;> simp [Nat.testBit_zero] at e f <;>
    split <;> first | exact sq_nonneg _ | skip
  all_goals
    have s : (a:ℤ)+2 ≤ b ∨ (b:ℤ)+2 ≤ a := by omega
    rcases s with v|v <;> nlinarith

variable {S T : Pattern}

def halfSq (S T : Pattern) : ℤ :=
  ∑ t ∈ range 93, ((hist S t:ℤ)-hist T t)^2

theorem score_le (hs : Legal S) (ht : Legal T) :
    (score (full S) (full T) : ℤ) ≤ halfSq S T := by
  apply le_trans (Int.ofNat_le.mpr (score_mask _ _))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,bits,
    show ∀ A : Finset ℕ, (A.card:ℤ) = ∑ _i ∈ A, (1:ℤ) by simp,
    sum_filter, Finset.mul_sum,← sum_add_distrib,halfSq]
  refine sum_le_sum fun i hi => ?_
  have b : i < 187 := by have := mem_range.mp hi;omega
  have p (V : Pattern) (hv : Legal V) :
      (full V).testBit (6*i) = (hist V i).testBit 0 := bit_full hv b (by decide : 0 < 6)
  simp only [secondOnly,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_div_two,
    p S hs,p T ht,bit_full hs b (by decide : 1 < 6),bit_full ht b (by decide : 1 < 6)]
  exact cost_bits _ _

end Diffraction.Margin
