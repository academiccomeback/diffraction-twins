import Diffraction.Atlas.Bits

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Shifts, clipping and union preserve unions. A test with every single
occupied site therefore certifies the neighbors of all binary masks. -/

structure Linear (f : ℕ → ℕ) : Prop where
  zero : f 0 = 0
  join : ∀ a b, f (a ||| b) = f a ||| f b

namespace Linear

variable {f g : ℕ → ℕ}

theorem point : Linear (fun n => n) := ⟨rfl,fun _ _ => rfl⟩

theorem add (hf : Linear f) (hg : Linear g) : Linear fun n => f n ||| g n := by
  refine ⟨by simp [hf.zero,hg.zero],?_⟩
  intro a b
  simp only [hf.join,hg.join]
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or,Bool.or_eq_true]
  tauto

theorem clip (hf : Linear f) (k : ℕ) : Linear fun n => f n &&& k :=
  ⟨by simp [hf.zero],by intro a b; rw [hf.join,Nat.and_or_distrib_right]⟩

theorem left (hf : Linear f) (k : ℕ) : Linear fun n => f n <<< k := by
  refine ⟨by simp [hf.zero],?_⟩
  intro a b
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [hf.join,Nat.testBit_shiftLeft,Nat.testBit_or,Bool.and_or_distrib_left]

theorem right (hf : Linear f) (k : ℕ) : Linear fun n => f n >>> k := by
  refine ⟨by simp [hf.zero],?_⟩
  intro a b
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [hf.join,Nat.testBit_shiftRight,Nat.testBit_or]

theorem compose (hf : Linear f) (hg : Linear g) : Linear fun n => f (g n) :=
  ⟨by rw [hg.zero,hf.zero],fun _ _ => by rw [hg.join,hf.join]⟩

theorem advance_ok (k p q : ℕ) : Linear (advance k p q) :=
  ((point.left k).clip p).add ((point.right k).clip q)

theorem grow_ok (s : Shape) (r : Rule) : Linear (grow s r) := by
  have h : Linear (horiz s) := advance_ok _ _ _
  have v : Linear (vert s) := advance_ok _ _ _
  have z : Linear (layer s) := advance_ok _ _ _
  have a := point.add h
  have b := a.add (v.compose a)
  cases r
  · exact (a.add v).add z
  · exact a.add v
  · exact a.add z
  · exact b.add (z.compose b)

theorem row_map (hf : Linear f) (g : ℕ → ℕ) (n : ℕ) :
    f (row g n) = row (fun i => f (g i)) n := by
  induction n with
  | zero => exact hf.zero
  | succ i ih => rw [row,hf.join,ih,row]

theorem apply_iff (hf : Linear f) {n m : ℕ} (e : m < 2^n) (j : ℕ) :
    (f m).testBit j = true ↔
      ∃ i < n, m.testBit i = true ∧ (f (bit i)).testBit j = true := by
  conv => lhs; rw [← marks_test e,marks,hf.row_map,row_iff]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  cases m.testBit i <;> simp [hf.zero]

end Linear

variable {s : Shape} {r : Rule} {m : ℕ}

theorem graph_columns (ok : graphs s = true) (r : Rule) :
    graphOK s r = true := by
  simp only [graphs,Bool.and_eq_true] at ok
  cases r
  · exact ok.1.1.1
  · exact ok.1.1.2
  · exact ok.1.2
  · exact ok.2

theorem grow_iff (ok : graphs s = true) (e : m < 2^s.volume) (j : ℕ) :
    (grow s r m).testBit j = true ↔ j < s.volume ∧
      ∃ i < s.volume, m.testBit i = true ∧ neighbor s r i j = true := by
  rw [(Linear.grow_ok s r).apply_iff e j]
  have col (i : ℕ) (hi : i < s.volume) :
      grow s r (bit i) = marks s.volume (neighbor s r i) :=
    eq_of_beq (every_iff.mp (graph_columns ok r) i hi)
  constructor
  · rintro ⟨i,hi,a,b⟩
    rw [col i hi,marks_iff] at b
    exact ⟨b.1,i,hi,a,b.2⟩
  rintro ⟨h,i,hi,a,b⟩
  exact ⟨i,hi,a,by rw [col i hi,marks_iff]; exact ⟨h,b⟩⟩

theorem grow_bound (ok : graphs s = true) (e : m < 2^s.volume) :
    grow s r m < 2^s.volume :=
  bound fun _ h => ((grow_iff ok e _).mp h).1

end Diffraction.Atlas
