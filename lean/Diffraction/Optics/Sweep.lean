import Diffraction.Optics.Correct
import Diffraction.Atlas.Interpret

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Half-open intervals of row identifiers. A leaf either proves
coverage from the two-layer search or supplies the row directly. -/

def Span (lo hi : ℕ) := ∀ j, lo ≤ j → j < hi → Covers (get j)

variable {a b c i : ℕ} {x : Entry}

theorem one (h : Covers (get i)) : Span i (i+1) := by
  intro j lo hi
  rwa [show j = i by omega]

theorem together (u : Span a b) (v : Span b c) : Span a c := by
  intro j lo hi
  by_cases e : j < b
  · exact u _ lo e
  exact v _ (not_lt.mp e) hi

theorem twinLayer (i : ℕ) (hi : i ≤ 262) (d : (get i).s.depth = 2)
    (c : Complete (atRow i)) : Span i (i+1) :=
  one (i:=i) (complete (get_mem i hi) d c)

theorem at_member (s : Span 1 263) (h : x ∈ entries) : Covers x := by
  obtain ⟨a,b⟩ := located h
  have eq := of_id h rfl a b
  have cov : Covers (get x.id) := s x.id a (Nat.lt_succ_of_le b)
  rwa [← eq] at cov

end Diffraction.Optics
