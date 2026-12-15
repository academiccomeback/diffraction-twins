import Diffraction.Optics.Choice
import Diffraction.Optics.Assignments

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! A split certificate quantifies over intervals of keys. An interval
may itself be split by a complete system of multiplier residues. No
externally chosen partition is assumed to be exhaustive. -/

variable {x : Task} {tie e lo mi hi width i j k : ℕ}

def Slab (x : Task) (tie e lo hi width i j : ℕ) :=
  ∀ p, i ≤ p → p < j → x.window tie e lo hi width p = true

def Segment (x : Task) (tie e lo hi : ℕ) :=
  ∀ key, lo ≤ key → key < hi → ∃ w ≤ x.n, ∀ p < 2^w,
    visits x.n x.u (block x.n (x.run tie e w p) e key)

def Works (x : Task) (tie : ℕ) :=
  ∀ e ≤ (x.k-tie)/2, Segment x tie e 0 (keys x.n e)

theorem slab_leaf (h : x.window tie e lo hi width i = true) :
    Slab x tie e lo hi width i (i+1) := by
  intro p a b
  rwa [show p=i by omega]

theorem slab_union (a : Slab x tie e lo hi width i j)
    (b : Slab x tie e lo hi width j k) : Slab x tie e lo hi width i k := by
  intro p h u
  by_cases t : p < j
  · exact a p h t
  exact b p (not_lt.mp t) u

theorem segment (h : width ≤ x.n)
    (test : Slab x tie e lo hi width 0 (2^width)) : Segment x tie e lo hi := by
  intro key left right
  refine ⟨width,h,?_⟩
  intro p hp
  have t := test p (Nat.zero_le _) hp
  unfold Task.window at t
  have u := every_iff.mp t (key-lo) (by omega)
  rwa [Nat.add_sub_of_le left] at u

theorem segment_leaf (h : x.slice tie e lo hi = true) : Segment x tie e lo hi :=
  segment (Nat.zero_le _) (slab_leaf (i:=0) (width:=0) h)

theorem segment_union (a : Segment x tie e lo mi) (b : Segment x tie e mi hi) :
    Segment x tie e lo hi := by
  intro key left right
  by_cases t : key < mi
  · exact a key left t
  exact b key (not_lt.mp t) right

theorem works_of_all (h : x.all tie = true) : Works x tie := by
  intro e he
  exact segment_leaf (every_iff.mp h _ (Nat.lt_succ_of_le he))

theorem works_three (h : (x.k-tie)/2 = 3)
    (a : Segment x tie 0 0 (keys x.n 0)) (b : Segment x tie 1 0 (keys x.n 1))
    (c : Segment x tie 2 0 (keys x.n 2)) (d : Segment x tie 3 0 (keys x.n 3)) :
    Works x tie := by
  intro e he
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  exact d

theorem works_two (h : (x.k-tie)/2 = 2)
    (a : Segment x tie 0 0 (keys x.n 0)) (b : Segment x tie 1 0 (keys x.n 1))
    (c : Segment x tie 2 0 (keys x.n 2)) :
    Works x tie := by
  intro e he
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 by omega) with rfl|rfl|rfl
  · exact a
  · exact b
  exact c

def Complete (x : Task) :=
  Works x 0 ∧ Works x.swap 1 ∧
  Works x.turn 0 ∧ Works x.turn.swap 1 ∧
  Works x.reflect 0 ∧ Works x.reflect.swap 1 ∧
  Works x.reflect.turn 0 ∧ Works x.reflect.turn.swap 1

theorem done_ok (ok : x.done = true) : Complete x := by
  simp only [Task.done,Task.region,Task.pair,Bool.and_eq_true] at ok
  exact ⟨works_of_all ok.1.1.1,works_of_all ok.1.1.2,works_of_all ok.1.2.1,works_of_all ok.1.2.2,
    works_of_all ok.2.1.1,works_of_all ok.2.1.2,works_of_all ok.2.2.1,works_of_all ok.2.2.2⟩

theorem run_selected {a : ℕ} (hu : x.u < 2^x.n) (ha : a < 2^x.n)
    (cost : wt x.n x.u a = e) (ok : Segment x tie e 0 (keys x.n e)) :
    ∃ w ≤ x.n, ∀ p < 2^w, visits x.n a (x.run tie e w p) := by
  obtain ⟨key,h,choice⟩ := key_exists hu ha cost
  obtain ⟨w,hw,all⟩ := ok key (Nat.zero_le _) h
  exact ⟨w,hw,fun p hp => choice _ (all p hp)⟩

end Diffraction.Optics
