import Diffraction.Atlas.ReturnProblem
import Diffraction.Atlas.Examples

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! The two exceptions on page 25. These witnesses are derived from the
original masks. At 82 erase the last layer. At 146 toggle the stated
zero-based lists. -/

def feasible (x : Entry) (k u v : ℕ) :=
  (x.s.volume < 128) && (0 < k) &&
  (mass x.s.volume (x.a ^^^ u) == k) && (mass x.s.volume (x.b ^^^ v) == k) &&
  samePower x.s u v && keeps x.s u v

theorem feasible_ok {x : Entry} {k u v : ℕ} (hx : x ∈ entries)
    (h : feasible x k u v = true) :
    Constrained x k (pixels x.s u) (pixels x.s v) := by
  simp only [feasible,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hv,pp⟩,ha⟩,hb⟩,same⟩,ret⟩ := h
  rw [← distance_eq] at ha hb
  refine ⟨⟨inside _ _,inside _ _,(power_iff hv).mp same,.inl ?_,ha.le,hb.le⟩,
    (keeps_iff (graph_of_member hx)).mp ret⟩
  intro e
  rw [e,Entry.A,distance] at ha
  simp at ha
  omega

/-- In a 6 × 4 × 3 box the indices with z = 2 are exactly 48 through 71. -/
def eraseTop (a : ℕ) := a &&& (bit 48 - 1)

theorem erase_iff (a : ℕ) (p : Point Axis) :
    p ∈ pixels ⟨6,4,3⟩ (eraseTop a) ↔ p ∈ pixels ⟨6,4,3⟩ a ∧ p 2 ≠ 2 := by
  by_cases hp : p ∈ box (dims ⟨6,4,3⟩)
  · have h := coords.mp hp
    simp only [lit hp,eraseTop,Nat.testBit_and,Bool.and_eq_true,bit_eq,
      Nat.testBit_two_pow_sub_one,decide_eq_true_eq,pos]
    change (0 ≤ p 0 ∧ p 0 < 6) ∧ (0 ≤ p 1 ∧ p 1 < 4) ∧ 0 ≤ p 2 ∧ p 2 < 3 at h
    refine and_congr Iff.rfl ?_
    omega
  simp only [mem_pixels,hp,false_and]

def toggled (a : ℕ) (l : List ℕ) := a ^^^ (l.map bit).sum

def edits146A := [1,6,7,13,15,18,19,25,44,62]
def edits146B := [2,6,8,14,15,18,20,26,44,62]

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem nine : let x := get 82
    Constrained x 9 (pixels x.s (eraseTop x.a)) (pixels x.s (eraseTop x.b)) := by
  exact feasible_ok (get_mem 82 (by decide)) (by decide +kernel)

theorem ten : let x := get 146
    Constrained x 10 (pixels x.s (toggled x.a edits146A)) (pixels x.s (toggled x.b edits146B)) := by
  exact feasible_ok (get_mem 146 (by decide)) (by decide +kernel)

end Diffraction.Atlas
