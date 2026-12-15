import Diffraction.Twelfth.Axes

set_option autoImplicit false
namespace Diffraction.Twelfth
open Enumeration.Manifest Enumeration.Grid Recovery Finset
open scoped Real

/-! A short certificate for all pairs of frequencies in the 12 by 12 grid.
The same witness list is used in each channel. A bit means that the
listed distinct labels give powers no more than one gap apart. -/

abbrev Witness := ℕ × ℕ

def bits (f : Witness → Bool) : List Witness → ℕ
  | [] => 0
  | x :: xs => Nat.bit (f x) (bits f xs)

theorem bit_common (f g : Witness → Bool) (w : List Witness) (k : ℕ)
    (a : (bits f w).testBit k = true) (b : (bits g w).testBit k = true) :
    ∃ x ∈ w, f x = true ∧ g x = true := by
  induction w generalizing k with
  | nil => simp [bits] at a
  | cons z zs ih =>
    cases k with
    | zero =>
      rw [bits,Nat.testBit_bit_zero] at a b
      exact ⟨z,List.mem_cons_self,a,b⟩
    | succ k =>
      rw [bits,Nat.testBit_bit_succ] at a b
      obtain ⟨x,h,fa,gb⟩ := ih k a b
      exact ⟨x,List.mem_cons_of_mem _ h,fa,gb⟩

theorem common (f g : Witness → Bool) (w : List Witness)
    (h : bits f w &&& bits g w ≠ 0) :
    ∃ x ∈ w, f x = true ∧ g x = true := by
  by_contra hn
  apply h
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases a : (bits f w).testBit k <;> cases b : (bits g w).testBit k <;> simp
  exact hn (bit_common f g w k a b)

structure Row where
  channel : ℕ
  a : Amp
  b : Amp
  mask : ℕ

def Row.close (r : Row) (x : Witness) :=
  near (code r.channel r.a r.b x.1) (code r.channel r.a r.b x.2)

def Row.valid (w : List Witness) (r : Row) : Bool :=
  decide (raw r.channel pa = r.a) && decide (raw r.channel pb = r.b) &&
    decide (bits r.close w = r.mask)

theorem Row.exact {w : List Witness} {r : Row} {x : Witness}
    (h : Row.valid w r = true) (hi : x.1 < 109) (hj : x.2 < 109) (e : r.close x = true) :
    |reading r.channel x.1 - reading r.channel x.2| ≤ gap := by
  simp only [Row.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [reading_eq hi,reading_eq hj,h.1.1,h.1.2]
  exact near_sound e

def validWitness (x : Witness) : Bool := decide (x.1 < x.2 ∧ x.2 < 109)

def meets (r s : Row) : Bool := decide (r.mask &&& s.mask ≠ 0)

theorem covered {w : List Witness} {rows : List Row}
    (hw : w.all validWitness = true)
    (hr : rows.all (Row.valid w) = true)
    (hc : rows.all (fun r => rows.all (meets r)) = true)
    {r s : Row} (a : r ∈ rows) (b : s ∈ rows) :
    ∃ i < 109, ∃ j < 109, i ≠ j ∧ distance r.channel s.channel i j ≤ gap := by
  have ea := List.all_eq_true.mp hr r a
  have eb := List.all_eq_true.mp hr s b
  have h : r.mask &&& s.mask ≠ 0 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hc r a) s b)
  have ma : bits r.close w = r.mask := of_decide_eq_true (Bool.and_eq_true_iff.mp ea).2
  have mb : bits s.close w = s.mask := of_decide_eq_true (Bool.and_eq_true_iff.mp eb).2
  rw [← ma,← mb] at h
  obtain ⟨x,hx,fa,fb⟩ := common _ _ _ h
  obtain ⟨hl,hj⟩ : x.1 < x.2 ∧ x.2 < 109 := of_decide_eq_true (List.all_eq_true.mp hw x hx)
  have hi := hl.trans hj
  exact ⟨_,hi,_,hj,hl.ne,max_le (Row.exact ea hi hj fa) (Row.exact eb hi hj fb)⟩

end Diffraction.Twelfth
