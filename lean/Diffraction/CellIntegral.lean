import Diffraction.General.FourierIntegral
import Diffraction.Recovery.Background

/-! Exact rectangular Fourier factors for the scalar inspection experiment.
A signed width gives the oriented integral used for an inward edge move.
No properties of electromagnetic solvers are assumed. -/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery.Cell
open Finset MeasureTheory
open scoped Real

def sinc (u : ℝ) : ℝ := if u = 0 then 1 else Real.sin (π*u)/(π*u)

theorem positive {u : ℝ} (h : |u| < 1) : 0 < sinc u := by
  have a : ∀ x : ℝ, 0 < x → x < 1 → 0 < Real.sin (π*x)/(π*x) := by
    intro x hx hl
    have he : π*x < π := by simpa using mul_lt_mul_of_pos_left hl Real.pi_pos
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) he) (by positivity)
  rw [abs_lt] at h
  rcases lt_trichotomy u 0 with hu|hu|hu
  · rw [sinc,if_neg hu.ne]
    simpa using a (-u) (by linarith) (by linarith)
  · simp [hu,sinc]
  rw [sinc,if_neg hu.ne']
  exact a u hu h.2

def stripe (k d : ℝ) : ℂ :=
  ∫ t in -(d/2)..(d/2), Complex.exp ((2 * (π:ℂ) * Complex.I * k) * t)

theorem stripe_eq (k d : ℝ) : stripe k d = ↑(d * sinc (k*d)) := by
  by_cases hd : d = 0
  · simp [stripe,hd]
  by_cases hk : k = 0
  · simp [stripe,sinc,hk,intervalIntegral.integral_const]
  let c : ℂ := 2 * π * Complex.I * k
  have piC : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have kC : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have dC : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) piC) Complex.I_ne_zero) kC
  have der (u : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (c*t)/c)
      (Complex.exp (c*u)) u := by
    have df := ((((hasDerivAt_id' u).ofReal_comp).const_mul c).cexp).div_const c
    simpa only [Complex.ofReal_one,mul_one,mul_div_cancel_right₀ _ hc] using df
  have hi : IntervalIntegrable (fun t : ℝ => Complex.exp (c*t)) volume (-(d/2)) (d/2) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  rw [stripe,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u) hi]
  let x : ℂ := π * ((k:ℂ)*d)
  have e1 : c * ((↑(d/2:ℝ)):ℂ) = x * Complex.I := by
    simp only [c,x,Complex.ofReal_div,Complex.ofReal_ofNat];ring
  have e2 : c * ((↑(-(d/2):ℝ)):ℂ) = (-x) * Complex.I := by
    rw [Complex.ofReal_neg,mul_neg,e1,neg_mul]
  rw [e1,e2,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    sinc,if_neg (mul_ne_zero hk hd)]
  push_cast
  unfold c x
  field_simp [Complex.I_ne_zero]
  ring

def rectangle (z : ℂ) (f g a b : ℝ) : ℂ :=
  ∫ v in -(b/2)..(b/2), ∫ u in -(a/2)..(a/2),
    z * Complex.exp (2 * (π:ℂ) * Complex.I * (↑f * u + ↑g * v))

theorem rectangle_eq (z : ℂ) (f g a b : ℝ) :
    rectangle z f g a b = ↑(a * b * sinc (f*a) * sinc (g*b)) * z := by
  have split (u v : ℝ) :
      z * Complex.exp (2 * (π:ℂ) * Complex.I * (↑f * u + ↑g * v)) =
      (z * Complex.exp (2 * (π:ℂ) * Complex.I * ↑g * v)) *
        Complex.exp (2 * (π:ℂ) * Complex.I * ↑f * u) := by
    rw [mul_add,← mul_assoc,← mul_assoc,Complex.exp_add]
    ring
  unfold rectangle
  simp_rw [split, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  change z * stripe g b * stripe f a = _
  rw [stripe_eq,stripe_eq]
  push_cast
  ring

/-- An oriented strip with centre (x,y) and signed side lengths a,b.
An inward displacement uses a negative side length. -/
theorem translated (x y f g a b : ℝ) :
    (∫ v in -(b/2)..(b/2), ∫ u in -(a/2)..(a/2),
      Complex.exp (2 * (π:ℂ) * Complex.I * (↑f * (x + u) + ↑g * (y + v)))) =
    ↑(a * b * sinc (f*a) * sinc (g*b)) *
      Complex.exp (2 * (π:ℂ) * Complex.I * (↑f * x + ↑g * y)) := by
  rw [← rectangle_eq]
  have h (u v : ℝ) : Complex.exp (2 * (π:ℂ) * Complex.I *
      (↑f * (x + u) + ↑g * (y + v))) =
      Complex.exp (2 * (π:ℂ) * Complex.I * (↑f * x + ↑g * y)) *
      Complex.exp (2 * (π:ℂ) * Complex.I * (↑f * u + ↑g * v)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  unfold rectangle
  simp_rw [h]

def pixelsField (q : Frequency (Fin 3)) (A : Routing.Mask (Fin 3)) : ℂ :=
  ∑ x ∈ A, rectangle (phasor q x) (q 0) (q 1) 1 1

theorem square_field (q : Frequency (Fin 3)) (A : Routing.Mask (Fin 3)) :
    pixelsField q A = ↑(sinc (q 0)*sinc (q 1)) * evaluate q (sites A) := by
  rw [pixelsField,evaluate_sites,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [rectangle_eq]
  simp

theorem reduced {q : Frequency (Fin 3)} (h₀ : |q 0| < 1) (h₁ : |q 1| < 1)
    (A : Routing.Mask (Fin 3)) :
    ‖pixelsField q A‖^2 / (sinc (q 0)*sinc (q 1))^2 = power (sites A) q := by
  rw [square_field,cell_factor,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (mul_pos (positive h₀) (positive h₁)).ne')

end Diffraction.Recovery.Cell
