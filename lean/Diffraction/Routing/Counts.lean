import Diffraction.Fault
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Figure 6. Exhaustive two-toggle count for the stated 7×5×2 bit masks
and exact detector values at (1/4,-1/4,0). -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Diffraction.Routing.Figure6
open Diffraction.Fault

/-- Evaluate a predicate once per unordered pair, at the indices i < j. -/
def pairsBefore (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => pairsBefore p i + if p i then 1 else 0

def pairs (p : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => pairs p j + pairsBefore (fun i => p i j) j

theorem pairsBefore_eq (p : ℕ → Bool) (n : ℕ) :
    pairsBefore p n = ((Finset.range n).filter (fun i => p i)).card := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp [pairsBefore]
  | succ n ih => rw [pairsBefore, ih, Finset.sum_range_succ]

theorem pairs_eq (p : ℕ → ℕ → Bool) (n : ℕ) :
    pairs p n = ∑ j ∈ Finset.range n, ((Finset.range j).filter (fun i => p i j)).card := by
  induction n with
  | zero => simp [pairs]
  | succ n ih => rw [pairs, ih, Finset.sum_range_succ, pairsBefore_eq]

def double (r i j : ℕ) := r ^^^ (1 <<< i) ^^^ (1 <<< j)

theorem pair_count : pairs (fun _ _ => true) forced.vol = 2415 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem broken_count :
    pairs (fun i j => !forced.cross (double fa i j)) forced.vol = 55 := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem bridged_count :
    pairs (fun i j => forced.cross (double fb i j)) forced.vol = 49 := by decide +kernel

theorem two_witnesses :
    forced.cross (double fa 42 21) = false ∧ forced.cross (double fb 0 2) = true := by
  decide +kernel

theorem amplitudes :
    wave (fun i => quarter (i%7 + 3*(i/7%5))) fa forced.vol = (7,-1) ∧
    wave (fun i => quarter (i%7 + 3*(i/7%5))) fb forced.vol = (5,-5) := by decide +kernel

theorem allBelow_at {p : ℕ → Bool} {n i : ℕ} (h : allBelow p n = true) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
    · exact h.1
    · exact ih h.2 hlt

def level (r i : ℕ) : ℤ := forcedPower (r ^^^ (1 <<< i))

theorem level_A (v : ℤ) :
    (∃ i < forced.vol, level fa i = v) ↔ v = 37 ∨ v = 49 ∨ v = 53 ∨ v = 65 := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    have h := allBelow_at quarter_readings.2.2.1 hi
    simpa [level] using h
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨4,by decide,by decide +kernel⟩
    · exact ⟨3,by decide,by decide +kernel⟩
    · exact ⟨1,by decide,by decide +kernel⟩
    · exact ⟨0,by decide,by decide +kernel⟩

theorem level_B (v : ℤ) :
    (∃ i < forced.vol, level fb i = v) ↔ v = 41 ∨ v = 61 := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    have h := allBelow_at quarter_readings.2.2.2 hi
    simpa [level] using h
  · rintro (rfl | rfl)
    · exact ⟨2,by decide,by decide +kernel⟩
    · exact ⟨0,by decide,by decide +kernel⟩

theorem detector_margin :
    (∀ i < forced.vol, ∀ j < forced.vol, 4 ≤ (level fa i - level fb j).natAbs) ∧
    ∃ i < forced.vol, ∃ j < forced.vol, (level fa i - level fb j).natAbs = 4 := by
  constructor
  · intro i hi j hj
    have := (level_A _).mp ⟨i,hi,rfl⟩
    have := (level_B _).mp ⟨j,hj,rfl⟩
    omega
  · exact ⟨4,by decide,2,by decide,by decide +kernel⟩

end Diffraction.Routing.Figure6

