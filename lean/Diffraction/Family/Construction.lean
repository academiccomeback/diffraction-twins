import Diffraction.Family.Masks
import Diffraction.Family.Electrical
import Diffraction.General.FourierBasic

/-! Theorem 3. All optical and electrical assertions use the same two masks. -/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Family
open General Finset

section Populations

variable {R : Type*} [CommRing R] (f : XY →+* R) (hx : f Xcell = 1)

include hx

private theorem eval_comb (s : ℕ) : f (comb s) = s := by
  simp [comb, map_sum, hx]

/-- The three coefficients at horizontal frequency zero are the row
populations before repetition. -/
theorem eval_A (r s : ℕ) : f (A r s) =
    ((3*(s:R)+2) + f Ycell^r*(7*(s:R)+5) + (f Ycell^r)^2*(2*(s:R)+2)) *
      (∑ j ∈ range r, f Ycell^j) := by
  simp only [A, Repeater.wire, Repeater.p, stack, map_add, map_mul, map_pow, map_sum,
    map_one, hx, eval_comb f hx, one_pow]
  ring

theorem eval_B (r s : ℕ) : f (B r s) =
    ((6*(s:R)+4) + f Ycell^r*(5*(s:R)+4) + (f Ycell^r)^2*((s:R)+1)) *
      (∑ j ∈ range r, f Ycell^j) := by
  simp only [B, Repeater.gap, stack, map_add, map_mul, map_pow, map_sum, map_one,
    hx, eval_comb f hx, one_pow]
  ring

end Populations

theorem amplitude_mass {p : XY} (hp : Binary p) : amplitude p 0 0 = (mass p : ℂ) := by
  rw [amplitude_sum]
  simp only [mass, weight, Nat.cast_sum]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  change (atXY p x y : ℂ) * _ = ((atXY p x y).natAbs : ℂ)
  rcases hp x y with h | h <;> simp [h]

theorem eval_X (v : ℝ) : fourierEval 0 v Xcell = 1 := by
  change amplitude (dot 1 0 1) 0 v = 1
  simp [amplitude_dot]

private theorem eval_Y_zero : fourierEval 0 0 Ycell = 1 := by
  change amplitude (dot 0 1 1) 0 0 = 1
  simp [amplitude_dot]

theorem mass_A (r s : ℕ) : mass (A r s) = r*(12*s+9) := by
  apply Nat.cast_injective (R := ℂ)
  rw [← amplitude_mass (binary_A r s), amplitude, eval_A _ (eval_X 0)]
  simp [eval_Y_zero]
  ring

theorem mass_B (r s : ℕ) : mass (B r s) = r*(12*s+9) := by
  apply Nat.cast_injective (R := ℂ)
  rw [← amplitude_mass (binary_B r s), amplitude, eval_B _ (eval_X 0)]
  simp [eval_Y_zero]
  ring

/-- The two masks are specified by closed formulas and have the sharp
claimed distances for each choice of adjacency. -/
structure Spec (r s : ℕ) : Prop where
  positive : 0 < r ∧ 0 < s
  binary : Binary (A r s) ∧ Binary (B r s)
  inside : InBox (7*s+5) (3*r) (A r s) ∧ InBox (7*s+5) (3*r) (B r s)
  population : mass (A r s) = r*(12*s+9) ∧ mass (B r s) = r*(12*s+9)
  ends : ∀ x y : ℤ, x = 0 ∨ x = 7*(s:ℤ)+4 → atXY (A r s) x y = atXY (B r s) x y
  correlations : corr (A r s) = corr (B r s)
  diffraction : ∀ u v, intensity (A r s) u v = intensity (B r s) u v
  wire : Wire Barrier.crosses (occupied (A r s)) (7*s+5) (3*r) r
  diagonalWire : Wire diagCrosses (occupied (A r s)) (7*s+5) (3*r) r
  gap : Gap Barrier.crosses (occupied (B r s)) (7*s+5) (3*r) s
  diagonalGap : Gap diagCrosses (occupied (B r s)) (7*s+5) (3*r) s

theorem theorem3 (r s : ℕ) (hr : 0 < r) (hs : 0 < s) : Spec r s := by
  obtain ⟨a,b,c,d⟩ := distances hr s
  exact ⟨⟨hr,hs⟩,⟨binary_A _ _,binary_B _ _⟩,⟨box_A _ _,box_B _ _⟩,
    ⟨mass_A _ _,mass_B _ _⟩,contacts _ _,homometry _ _,intensity_eq_of_corr (homometry _ _),
    by rw [board_A]; exact a,by rw [board_A]; exact b,
    by rw [board_B]; exact c,by rw [board_B]; exact d⟩

end Diffraction.Family
