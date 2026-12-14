import Diffraction.Returns.Bits
import Diffraction.Concrete

set_option autoImplicit false
noncomputable section
namespace Diffraction.Returns
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! Translating each leaf word into a set of at most four sites.
A repeated position toggles twice and cancels. Any slot above 53 is
ignored. This makes the soundness proof independent of the generator. -/

def initial (b : Bool) : Pattern :=
  (range 54).filter (fun i => (if b then pb else pa).testBit i = true)

def slot (i : ℕ) : Pattern := if i < 54 then {i} else ∅

def side (u : ℕ) : Bool := (u / 16777216 != 0)

def edits (u : ℕ) : Pattern :=
  change (change (change (slot (u % 64)) (slot (u / 64 % 64)))
    (slot (u / 4096 % 64))) (slot (u / 262144 % 64))

def paint (b : Bool) (E : Pattern) := change (initial b) E

theorem initial_legal (b : Bool) : Legal (initial b) :=
  fun _ h => mem_range.mp (mem_filter.mp h).1

theorem slot_legal (i : ℕ) : Legal (slot i) := by
  unfold slot
  split <;> simp_all [Legal]

theorem slot_small (i : ℕ) : (slot i).card ≤ 1 := by
  unfold slot
  split <;> simp

theorem change_small (S T : Pattern) : (change S T).card ≤ S.card + T.card := by
  have inc : change S T ⊆ S ∪ T := by
    intro i h
    exact mem_union.mpr ((change_mem i).mp h |>.imp And.left And.left)
  exact (card_le_card inc).trans (card_union_le _ _)

theorem edits_legal (u : ℕ) : Legal (edits u) := by
  unfold edits
  repeat first | apply Legal.change_ok | apply slot_legal

theorem edits_small (u : ℕ) : (edits u).card ≤ 4 := by
  unfold edits
  have a := change_small (slot (u % 64)) (slot (u / 64 % 64))
  have b := change_small (change (slot (u % 64)) (slot (u / 64 % 64))) (slot (u / 4096 % 64))
  refine (change_small _ _).trans ?_
  have := slot_small (u % 64)
  have := slot_small (u / 64 % 64)
  have := slot_small (u / 4096 % 64)
  have := slot_small (u / 262144 % 64)
  omega

theorem slot_ink (i : ℕ) : ink (slot i) = mark i := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [bit_ink]
  by_cases h : i < 54
  · simp [slot,mark,h,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,low,high]
  · simp [slot,mark,h]

theorem ink_sum {S : Pattern} (hs : Legal S) :
    ink S = (∑ i ∈ S, 2^low i) + (∑ i ∈ S, 2^high i) := by
  rw [ink,places,sum_union (separate hs hs), sum_image low_inj.injOn, sum_image (high_inj hs)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem initial_value (b : Bool) : ink (initial b) = source b := by
  rw [ink_sum (initial_legal b),initial,sum_filter,sum_filter]
  cases b <;> decide +kernel

theorem compiled_ink (u : ℕ) : packed u = ink (paint (side u) (edits u)) := by
  rw [paint,changed_bits (initial_legal _) (edits_legal _),initial_value,edits,
    changed_bits (((slot_legal _).change_ok (slot_legal _)).change_ok (slot_legal _)) (slot_legal _),
    changed_bits ((slot_legal _).change_ok (slot_legal _)) (slot_legal _),
    changed_bits (slot_legal _) (slot_legal _)]
  simp only [packed,side,slot_ink,Nat.xor_assoc]

end Diffraction.Returns
