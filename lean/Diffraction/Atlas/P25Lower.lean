import Diffraction.Atlas.P25Run82
import Diffraction.Atlas.P25Run146

/-! The two large constrained lower bounds. In the nontrivial part of
each search, all remaining pairs have equal circuit states. A conducting
first mask must meet an electrode, even if some old contacts were edited. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Routing Enumeration Enumeration.Manifest Enumeration.Grid
variable {x : Entry} {s : Shape} {k : ℕ} {A B : Routing.Mask Axis}

def matchedReturns (x : Entry) (k : ℕ) : Set (Routing.Mask Axis × Routing.Mask Axis) :=
  {p | Optical x k p.1 p.2 ∧ Match 0 (dims x.s) p.1 p.2}

namespace P25

theorem invert_twice (w : Point Axis) (A : Routing.Mask Axis) :
    inverted w (inverted w A) = A := by
  ext q
  rw [in_mirror,in_mirror,mirror_twice]

def Classified (x : Entry) (k : ℕ) : Prop :=
  ∀ ⦃A B⦄, Hard x k A B → (encode x.s A,encode x.s B) ∈ extra x

def agree (x : Entry) : Bool :=
  (extra x).all fun p => test x.s .face p.1 == test x.s .face p.2

theorem agree82 : agree ex82 = true := by decide +kernel
theorem agree146 : agree ex146 = true := by decide +kernel

theorem circuit (c : Classified x k) (ok : graphs x.s = true) (check : agree x = true)
    (h : (A,B) ∈ matchedReturns x k) (e : HasEnd x.s A) :
    Cross 0 Face (dims x.s) A ↔ Cross 0 Face (dims x.s) B := by
  obtain ⟨opt,contacts⟩ := h
  by_cases eq : A = B
  · rw [eq]
  by_cases rot : inverted (dims x.s) A = B
  · subst B
    exact ⟨inverted_cross,fun p => by simpa only [invert_twice] using inverted_cross p⟩
  have member := c ⟨opt,contacts,e,eq,rot⟩
  have testEq := beq_iff_eq.mp (List.all_eq_true.mp check _ member)
  have same := Bool.eq_iff_iff.mp testEq
  change test x.s .face (encode x.s A) = true ↔ test x.s .face (encode x.s B) = true at same
  rw [test_iff ok,test_iff ok,pixels_encode opt.insideP,pixels_encode opt.insideQ] at same
  exact same

theorem noReturn (c : Classified x k) (ok : graphs x.s = true) (check : agree x = true) :
    NoReturn x k := by
  intro A B h
  obtain ⟨p,reach,exit⟩ := h.2.on
  exact h.2.off ((circuit c ok check ⟨h.1,h.2.contacts⟩ ⟨p,reach.mem,.inr exit⟩).mp h.2.on)

end P25

open P25

theorem exclusion82 (hx : x ∈ entries) (i : x.id = 82) : NoReturn x 8 := by
  rw [eq82 hx i]
  exact noReturn hard82 graph82 agree82

theorem exclusion146 (hx : x ∈ entries) (i : x.id = 146) : NoReturn x 9 := by
  rw [eq146 hx i]
  exact noReturn hard146 graph146 agree146

end Diffraction.Atlas
