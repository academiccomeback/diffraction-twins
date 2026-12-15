import Diffraction.Recovery.DirectSum
import Diffraction.Recovery.DirectReturn

/-!
# Two optical consequences of the hand constructions

The four changes on each area-54 side give a new common spectrum.
The area-55 example also has an immediate optical return by deleting
one translated tile on each side.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Direct
open General Returns

theorem half_eval :
    fourierEval 0 (1/2) Xcell = 1 ∧ fourierEval 0 (1/2) Ycell = -1 := by
  constructor
  · change amplitude (dot 1 0 1) 0 (1/2) = 1
    rw [amplitude_dot]
    simp
  change amplitude (dot 0 1 1) 0 (1/2) = -1
  rw [amplitude_dot,Int.cast_one,one_mul]
  apply Eq.trans _ Complex.exp_pi_mul_I
  congr 1
  push_cast
  ring

theorem half_residual : fourierEval 0 (1/2) V = 11 := by
  have hy : rowEval (1/2) Y₁ = -1 := by
    have hz := half_eval.2
    rw [show Ycell = liftY Y₁ from rfl,liftY_apply,fourierEval_single,phase_zero,mul_one] at hz
    exact hz
  have hp (n : ℤ) : phase 0 n = 1 := by simp [phase]
  simp only [V,H,alt,map_add,fourierEval_single,map_sub,map_pow,map_one,hy,hp]
  norm_num

theorem changed_spectrum :
    intensity (image 6 9 pa) 0 (1/2) = 121 ∧
    intensity (sheet (paint false firstEdits)) 0 (1/2) = 81 ∧
    intensity (image 6 9 pb) 0 (1/2) = 121 ∧
    intensity (sheet (paint true secondEdits)) 0 (1/2) = 81 := by
  rw [← clean_power,← four_edit_return,plane_a,A,first_change]
  have hu : fourierEval 0 (1/2) U = 1 := by
    norm_num [base_poly,half_eval.1,half_eval.2]
  norm_num [intensity,amplitude,hu,half_residual,delta,half_eval.1,half_eval.2]

theorem translated_corr (p : XY) (x y : ℤ) :
    corr (dot x y 1 * p) = corr p := by
  rw [corr,map_mul,dot_turn,mul_mul_mul_comm,dot_mul,add_neg_cancel,add_neg_cancel,
    one_mul,dot_zero,one_mul,corr]

theorem layout_power (S T : List Site) (a b : Site) (u v : ℝ) :
    intensity (poly (layout S T a false)) u v = intensity (poly (layout S T b true)) u v := by
  apply intensity_eq_of_corr
  rw [layout_factor,layout_factor,translated_corr,translated_corr,if_neg (by decide : ¬ false=true),
    if_pos rfl]
  simp only [corr,map_mul,turn_turn]
  ring

def reducedA := layout base55.tail tile55 (0,0) false
def reducedB := layout base55.tail tile55 (2,3) true

theorem delete_tile :
    (marks 5 11 sa).Perm ([(0,0),(1,1),(2,3)] ++ reducedA) ∧
    (marks 5 11 sb).Perm ([(2,3),(1,2),(0,0)] ++ reducedB) ∧
    reducedA.Nodup ∧ reducedB.Nodup ∧ reducedA.length = 21 ∧ reducedB.length = 21 ∧
    ∀ u v, intensity (poly reducedA) u v = intensity (poly reducedB) u v := by
  refine ⟨?_,?_,?_,?_,?_,?_,layout_power _ _ _ _⟩ <;> decide +kernel

end Diffraction.Direct

