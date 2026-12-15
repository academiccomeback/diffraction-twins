import Diffraction.Recovery.LevelCounts
import Diffraction.Concrete

set_option autoImplicit false
namespace Diffraction.Twelfth
open Enumeration.Manifest Enumeration.Grid Recovery Finset
open scoped Real

/-! At a twelfth turn each amplitude is an integral linear combination of
1, ζ, ζ² and ζ³, where ζ = exp(π i/6). Each power is an integer plus
an integer multiple of √3. These operations use no numerical angles. -/

abbrev Amp := (ℤ × ℤ) × (ℤ × ℤ)
abbrev Level := ℤ × ℤ

noncomputable def value (v : Level) : ℝ := v.1 + (v.2 : ℝ)*√3
noncomputable def amplitude (p : Amp) : ℂ :=
  ⟨(2*p.1.1 + p.2.1 + (p.1.2:ℝ)*√3)/2,
   (2*p.2.2 + p.1.2 + (p.2.1:ℝ)*√3)/2⟩
def squared (p : Amp) : Level :=
  let a := p.1.1
  let b := p.1.2
  let c := p.2.1
  let d := p.2.2
  (a^2+b^2+c^2+d^2+a*c+b*d,a*b+b*c+c*d)

def rotate (p : Amp) : Amp := ((-p.2.2,p.1.1),(p.1.2+p.2.2,p.2.1))
def turn : ℕ → Amp
  | 0 => ((1,0),(0,0))
  | n+1 => rotate (turn n)

noncomputable def zeta : ℂ := root (π/6)

theorem zeta_parts : zeta = (⟨√3/2,1/2⟩ : ℂ) := by
  apply Complex.ext
  · exact (Complex.exp_ofReal_mul_I_re (π/6)).trans Real.cos_pi_div_six
  · exact (Complex.exp_ofReal_mul_I_im (π/6)).trans Real.sin_pi_div_six

theorem amplitude_add (p q : Amp) : amplitude (p+q) = amplitude p + amplitude q := by
  apply Complex.ext <;> simp [amplitude] <;> ring

theorem amplitude_neg (p : Amp) : amplitude (-p) = -amplitude p := by
  apply Complex.ext <;> simp [amplitude] <;> ring

theorem amplitude_rotate (p : Amp) : amplitude (rotate p) = amplitude p * zeta := by
  have h : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  rw [zeta_parts]
  apply Complex.ext <;> simp [amplitude,rotate]
  · linear_combination -(p.1.2 : ℝ)/4 * h
  · linear_combination -(p.2.1 : ℝ)/4 * h

theorem amplitude_turn (j : ℕ) : amplitude (turn j) = zeta ^ j := by
  induction j with
  | zero => apply Complex.ext <;> simp [turn,amplitude]
  | succ j ih => rw [turn,amplitude_rotate,ih,pow_succ]

theorem zeta_order : zeta ^ 12 = 1 := by
  rw [← amplitude_turn, show turn 12 = turn 0 by decide +kernel, amplitude_turn,pow_zero]

theorem amplitude_mod (j : ℕ) : amplitude (turn (j % 12)) = zeta ^ j := by
  rw [amplitude_turn]
  conv => rhs; rw [← Nat.mod_add_div j 12,pow_add,pow_mul,zeta_order,one_pow,mul_one]

theorem norm_amplitude (p : Amp) : ‖amplitude p‖ ^ 2 = value (squared p) := by
  have h : (√3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [amplitude,value,squared,Int.cast_add,Int.cast_mul,Int.cast_pow]
  linear_combination (((p.1.2:ℝ)^2+(p.2.1:ℝ)^2)/4)*h

end Diffraction.Twelfth
