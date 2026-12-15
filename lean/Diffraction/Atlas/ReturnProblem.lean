import Diffraction.Atlas.Validation

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Page 25. An edit may change either contact face. Two independent
edit sets are allowed. Their cost is the larger of their cardinalities. -/

def distance (A B : Routing.Mask Axis) := ((A \ B) ∪ (B \ A)).card

structure Optical (x : Entry) (k : ℕ) (P Q : Routing.Mask Axis) : Prop where
  insideP : P ⊆ box (dims x.s)
  insideQ : Q ⊆ box (dims x.s)
  same : Homometric P Q
  changed : P ≠ x.A ∨ Q ≠ x.B
  first : distance x.A P ≤ k
  second : distance x.B Q ≤ k

structure Functional (s : Shape) (P Q : Routing.Mask Axis) : Prop where
  contacts : Match 0 (dims s) P Q
  on : Cross 0 Face (dims s) P
  off : ¬ Cross 0 Face (dims s) Q

def Constrained (x : Entry) (k : ℕ) (P Q : Routing.Mask Axis) :=
  Optical x k P Q ∧ Functional x.s P Q

def NoReturn (x : Entry) (k : ℕ) := ∀ P Q, ¬ Constrained x k P Q

def ConstrainedRadius (x : Entry) (k : ℕ) :=
  (∃ P Q, Constrained x k P Q) ∧ ∀ j < k, NoReturn x j

def OpticalRadius (x : Entry) (k : ℕ) :=
  (∃ P Q, Optical x k P Q) ∧ ∀ j < k, ∀ P Q, ¬ Optical x j P Q

variable {x : Entry} {s : Shape} {k j a b : ℕ} {P Q : Routing.Mask Axis}

theorem distance_eq (s : Shape) (a b : ℕ) :
    distance (pixels s a) (pixels s b) = mass s.volume (a ^^^ b) := by
  rw [mass_ok,change_count,distance]

theorem encode_distance (hp : P ⊆ box (dims s)) (hq : Q ⊆ box (dims s)) :
    distance P Q = mass s.volume (encode s P ^^^ encode s Q) := by
  rw [← distance_eq,pixels_encode hp,pixels_encode hq]

theorem Optical.weaken (h : Optical x j P Q) (le : j ≤ k) : Optical x k P Q :=
  ⟨h.insideP,h.insideQ,h.same,h.changed,h.first.trans le,h.second.trans le⟩

theorem Constrained.weaken (h : Constrained x j P Q) (le : j ≤ k) : Constrained x k P Q :=
  ⟨h.1.weaken le,h.2⟩

theorem keeps_iff (ok : graphs s = true) :
    keeps s a b = true ↔ Functional s (pixels s a) (pixels s b) := by
  simp only [keeps,electrical,Bool.and_eq_true,sameEnds_iff,test_iff ok,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq]
  exact ⟨fun ⟨u,v,w⟩ => ⟨u,v,w⟩,fun h => ⟨h.contacts,h.on,h.off⟩⟩

theorem lower_bound (e : NoReturn x k) (h : ∃ P Q, Constrained x (k+1) P Q) :
    ConstrainedRadius x (k+1) :=
  ⟨h,fun _ l P Q b => e P Q (b.weaken (Nat.le_of_lt_succ l))⟩

end Diffraction.Atlas
