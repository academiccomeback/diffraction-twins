import Diffraction.Barrier

/-! A crossing can also be required to fail when diagonal steps are allowed. -/
set_option autoImplicit false
namespace Diffraction.Family
open Barrier

inductive DiagReach (P : Board) : ℕ → ℕ → Prop where
  | start {y} : P 0 y → DiagReach P 0 y
  | step {x y i j} : DiagReach P x y → P i j →
    (i ≤ x + 1 ∧ x ≤ i + 1 ∧ j ≤ y + 1 ∧ y ≤ j + 1) → DiagReach P i j

def diagCrosses (P : Board) (w : ℕ) : Prop := ∃ j, DiagReach P (w-1) j

theorem diag_of_reach {P : Board} {x y : ℕ} (h : Reach P x y) : DiagReach P x y := by
  induction h with
  | start hp => exact .start hp
  | step _ hp hstep ih => exact .step ih hp (by omega)

theorem diag_of_crosses {P : Board} {w : ℕ} (h : crosses P w) : diagCrosses P w := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,diag_of_reach hj⟩

/-- A path with horizontal increments at most one cannot skip a missing column. -/
theorem diag_barrier {P : Board} {c : ℕ} (hole : ∀ j, ¬ P c j)
    {x y : ℕ} (h : DiagReach P x y) : x < c := by
  induction h with
  | @start y hp =>
    have : 0 ≠ c := by rintro rfl; exact hole y hp
    omega
  | @step x y i j _ hp hstep ih =>
    have : i ≠ c := by rintro rfl; exact hole j hp
    omega

theorem no_diag_of_empty_col {P : Board} {w c : ℕ} (hc : c < w)
    (hole : ∀ j, ¬ P c j) : ¬ diagCrosses P w := by
  rintro ⟨j,hj⟩
  have := diag_barrier hole hj
  omega

end Diffraction.Family
