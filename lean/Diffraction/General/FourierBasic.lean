import Diffraction.General.Plane
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Fourier evaluation of finite planar masks

Both frequency coordinates are in cycles per lattice spacing. Evaluation is
a ring map, even for signed integer coefficients and negative exponents.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Real ComplexConjugate

/-- Phase for an integer displacement at the frequency `u`. -/
def phase (u : ℝ) (x : ℤ) : ℂ := Complex.exp (2 * π * Complex.I * (u : ℂ) * x)

@[simp] theorem phase_zero (u : ℝ) : phase u 0 = 1 := by simp [phase]

theorem phase_add (u : ℝ) (x y : ℤ) :
    phase u (x+y) = phase u x * phase u y := by
  simp [phase, mul_add, Complex.exp_add]

@[simp] theorem phase_neg (u : ℝ) (x : ℤ) : phase u (-x) = conj (phase u x) := by
  simp [phase, ← Complex.exp_conj, map_ofNat]

def phaseHom (u : ℝ) : Multiplicative ℤ →* ℂ where
  toFun x := phase u x.toAdd
  map_one' := phase_zero u
  map_mul' x y := phase_add u x.toAdd y.toAdd

/-- Evaluate the polynomial in the row variable. -/
def rowEval (v : ℝ) : Y →+* ℂ :=
  liftNCRingHom (Int.castRingHom ℂ) (phaseHom v) (fun _ _ => Commute.all _ _)

/-- Evaluate both Laurent variables on the unit circle. -/
def fourierEval (u v : ℝ) : XY →+* ℂ :=
  liftNCRingHom (rowEval v) (phaseHom u) (fun _ _ => Commute.all _ _)

/-- Optical amplitude, with the common single-cell form factor removed. -/
def amplitude (p : XY) (u v : ℝ) : ℂ := fourierEval u v p

/-- Reduced power in the coherent single-scattering model. -/
def intensity (p : XY) (u v : ℝ) : ℝ := ‖amplitude p u v‖ ^ 2

theorem rowEval_sum (p : Y) (v : ℝ) :
    rowEval v p = ∑ y ∈ p.coeff.support, (p.coeff y : ℂ) * phase v y := rfl

theorem fourierEval_sum (p : XY) (u v : ℝ) :
    fourierEval u v p = ∑ x ∈ Columns p, rowEval v (p.coeff x) * phase u x := rfl

theorem amplitude_sum (p : XY) (u v : ℝ) :
    amplitude p u v = ∑ x ∈ Columns p, ∑ y ∈ (p.coeff x).coeff.support,
      (atXY p x y : ℂ) * Complex.exp (2 * π * Complex.I * ((u : ℂ) * x + (v : ℂ) * y)) := by
  rw [amplitude, fourierEval_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [rowEval_sum, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_add, Complex.exp_add]
  unfold atXY phase
  simp only [mul_assoc, mul_comm, mul_left_comm]

@[simp] theorem rowEval_single (v : ℝ) (y b : ℤ) :
    rowEval v (single y b) = (b : ℂ) * phase v y := by
  rw [rowEval, liftNCRingHom_single]
  rfl

@[simp] theorem fourierEval_single (u v : ℝ) (x : ℤ) (p : Y) :
    fourierEval u v (single x p) = rowEval v p * phase u x := by
  rw [fourierEval, liftNCRingHom_single]
  rfl

theorem amplitude_dot (x y b : ℤ) (u v : ℝ) :
    amplitude (dot x y b) u v =
      (b : ℂ) * Complex.exp (2 * π * Complex.I * ((u : ℂ) * x + (v : ℂ) * y)) := by
  rw [amplitude, dot, fourierEval_single, rowEval_single, mul_add, Complex.exp_add]
  unfold phase
  simp only [mul_assoc, mul_comm, mul_left_comm]

@[simp] theorem rowEval_revY (v : ℝ) (p : Y) :
    rowEval v (revY p) = conj (rowEval v p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single y b => simp only [revY_single, rowEval_single, map_mul, map_intCast, phase_neg]

@[simp] theorem fourierEval_turn (u v : ℝ) (p : XY) :
    fourierEval u v (turn p) = conj (fourierEval u v p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single x p => simp only [turn_single, fourierEval_single, map_mul, rowEval_revY, phase_neg]

/-- The full, nonperiodic autocorrelation gives the power at each frequency. -/
theorem fourierEval_corr (u v : ℝ) (p : XY) :
    fourierEval u v (corr p) = (intensity p u v : ℂ) := by
  rw [corr, map_mul, fourierEval_turn, Complex.mul_conj, intensity, Complex.sq_norm, amplitude]

theorem intensity_eq_of_corr {p q : XY} (hc : corr p = corr q) (u v : ℝ) :
    intensity p u v = intensity q u v := by
  apply Complex.ofReal_injective
  rw [← fourierEval_corr, ← fourierEval_corr, hc]

end Diffraction.General
