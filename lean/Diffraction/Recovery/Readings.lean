import Diffraction.Recovery.Parity
import Diffraction.Concrete
import Mathlib.Tactic.LinearCombination

/-!
# Exact readings for Figure 1 at the parity angle

The algebraic identity `2*z² = z-2` permits an integer pair to represent
the scaled amplitude. This avoids transcendental numerical evaluation.
The source masks are the same row integers used in the finite search.
-/
set_option autoImplicit false
namespace Diffraction.Recovery
open scoped ComplexConjugate

def maskBits (m : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => m.testBit n :: maskBits m n

@[simp] theorem maskBits_length (m n : ℕ) : (maskBits m n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [maskBits,ih]

namespace Exact

/-- Coefficient pair for `a + b*z`. -/
abbrev Pair := ℤ × ℤ

noncomputable def eval (z : ℂ) (p : Pair) : ℂ := (p.1:ℂ) + p.2 * z

def advance (p : Pair) : Pair := (-2*p.2,2*p.1+p.2)

def step : ℕ → Pair
  | 0 => (1,0)
  | n+1 => advance (step n)

def scaledWave : List Bool → Pair
  | [] => (0,0)
  | b :: bs => scaledWave bs + scaledWave bs + if b then step (bs.length+1) else 0

def numerator (p : Pair) : ℤ := 2*p.1^2 + p.1*p.2 + 2*p.2^2

theorem eval_add (z : ℂ) (p q : Pair) : eval z (p+q) = eval z p + eval z q := by
  simp [eval]
  ring

variable {z : ℂ}

theorem eval_advance (hu : z * conj z = 1) (hc : 2 * (z + conj z) = 1) (p : Pair) :
    eval z (advance p) = 2*z * eval z p := by
  simp only [eval,advance,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
  linear_combination 2 * (p.2:ℂ) * hu - (p.2:ℂ) * z * hc

theorem eval_step (hu : z * conj z = 1) (hc : 2 * (z + conj z) = 1) (n : ℕ) :
    eval z (step n) = 2^n * z^n := by
  induction n with
  | zero => simp [step,eval]
  | succ n ih =>
    rw [step,eval_advance hu hc,ih,pow_succ,pow_succ]
    ring

theorem eval_wave (hu : z * conj z = 1) (hc : 2 * (z + conj z) = 1) (bs : List Bool) :
    eval z (scaledWave bs) = 2^bs.length * Decoder.wave z bs := by
  induction bs with
  | nil => simp [scaledWave,eval,Decoder.wave]
  | cons b bs ih =>
    rw [scaledWave,eval_add,eval_add,ih,Decoder.wave,List.length_cons]
    cases b
    · simp [eval,pow_succ]
      ring
    · rw [if_pos rfl, if_pos rfl, eval_step hu hc, pow_succ]
      ring

theorem twice_square (hu : z * conj z = 1) (hc : 2 * (z + conj z) = 1) (p : Pair) :
    (numerator p : ℂ) = 2 * eval z p * conj (eval z p) := by
  simp only [numerator,eval,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    map_add,map_mul,map_intCast]
  linear_combination -2 * (p.2:ℂ)^2 * hu - (p.1:ℂ) * p.2 * hc

theorem scaled_power (hu : z * conj z = 1) (hc : 2 * (z + conj z) = 1) {p : Pair}
    {I : ℝ} {u : ℂ} {m : ℤ} {n : ℕ}
    (hp : eval z p = 2^n * u) (hi : (I:ℂ) = u * conj u)
    (hm : numerator p = 2^(n+1) * m) :
    (2:ℝ)^n * I = m := by
  have he := twice_square hu hc p
  rw [hm,hp,map_mul,map_pow,map_ofNat,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, hi, Complex.ofReal_intCast]
  apply mul_left_cancel₀ (show (2:ℂ)^(n+1) ≠ 0 by norm_num)
  rw [he]
  ring

theorem readings (bs : List Bool) (w : ℕ) {θ : ℝ} (hc : Real.cos θ = 1/4)
    {p q : ℤ}
    (hp : numerator (scaledWave bs) = 2^(bs.length+1) * p)
    (hq : numerator (scaledWave bs + (2^bs.length,0)) = 2^(bs.length+1) * q) :
    (2:ℝ)^bs.length * rayPower w θ (raster w bs) = p ∧
    (2:ℝ)^bs.length * rayPower w θ (raster w bs + indexZero) = q := by
  have ha := eval_wave (root_norm θ) (root_cos hc) bs
  obtain ⟨h₁,h₂⟩ := raster_readings w θ bs
  refine ⟨scaled_power (root_norm θ) (root_cos hc) ha h₁ hp,
    scaled_power (root_norm θ) (root_cos hc) ?_ h₂ hq⟩
  rw [eval_add,ha]
  simp [eval,mul_add]

end Exact

def figureA := maskBits Diffraction.pa 54
def figureB := maskBits Diffraction.pb 54

open Exact in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem readings_check :
    numerator (scaledWave figureA) = 2^(figureA.length+1) * 8395623394696476 ∧
    numerator (scaledWave figureA + (2^figureA.length,0)) = 2^(figureA.length+1) * 33248873585190646 ∧
    numerator (scaledWave figureB) = 2^(figureB.length+1) * 8395623394696476 ∧
    numerator (scaledWave figureB + (2^figureB.length,0)) = 2^(figureB.length+1) * 41842577522732446 := by
  decide +kernel

/-- All six entries of the table are exact equalities of real powers
and differences scaled by the displayed denominator. -/
theorem figure_readings {θ : ℝ} (hc : Real.cos θ = 1/4) :
    let A := raster 6 figureA
    let B := raster 6 figureB
    (2:ℝ)^54 * rayPower 6 θ A = 8395623394696476 ∧
    (2:ℝ)^54 * rayPower 6 θ B = 8395623394696476 ∧
    (2:ℝ)^54 * rayPower 6 θ (A+indexZero) = 33248873585190646 ∧
    (2:ℝ)^54 * rayPower 6 θ (B+indexZero) = 41842577522732446 ∧
    (2:ℝ)^54 * contrast 6 θ A = 6838851681012186 ∧
    (2:ℝ)^54 * contrast 6 θ B = 15432555618553986 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := readings_check
  obtain ⟨a,b⟩ := Exact.readings figureA 6 hc h₁ h₂
  obtain ⟨c,d⟩ := Exact.readings figureB 6 hc h₃ h₄
  have ha : figureA.length = 54 := maskBits_length _ _
  have hb : figureB.length = 54 := maskBits_length _ _
  rw [ha] at a b
  rw [hb] at c d
  simp only [Int.cast_ofNat] at a b c d
  refine ⟨a,c,b,d,?_,?_⟩ <;> unfold contrast <;> linarith

namespace Exact

/-- A linear-time implementation of two successive harmonic numerators. -/
def adjacent : ℕ → ℤ × ℤ
  | 0 => (2,1)
  | n+1 => ((adjacent n).2,(adjacent n).2-4*(adjacent n).1)

theorem adjacent_eq (n : ℕ) : adjacent n = (Decoder.q n,Decoder.q (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [adjacent, ih, Decoder.q]

/-- Retain the final quotient, so a failed admission test is visible. -/
def trace : ℕ → ℤ → List Bool × ℤ
  | 0,m => ([],m)
  | n+1,m =>
    let b := decide (m % 2 = 1)
    let next := trace n ((m - (if b then (adjacent n).2 else 0))/2)
    (b :: next.1,next.2)

theorem trace_eq (n : ℕ) (m : ℤ) : (trace n m).1 = Decoder.readBits n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp only [trace,adjacent_eq,Decoder.readBits,ih]

def disagreements (as bs : List Bool) : ℕ :=
  ((as.zip bs).filter fun p => p.1 != p.2).length

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem rounding_check :
    let r := trace 54 6838851681012192
    r.1.length = 54 ∧ disagreements r.1 figureA = 20 ∧ r.2 = -3 := by
  decide +kernel

/-- Rounding to 49 fractional places and rescaling to 54 places. -/
noncomputable def round49 (D : ℝ) : ℤ := 32 * ⌊2^49 * D + 1/2⌋

theorem rounding_failure {θ : ℝ} (hc : Real.cos θ = 1/4) :
    let m := round49 (contrast 6 θ (raster 6 figureA))
    (Decoder.readBits 54 m).length = 54 ∧
    disagreements (Decoder.readBits 54 m) figureA = 20 ∧ (trace 54 m).2 = -3 := by
  have he := (figure_readings hc).2.2.2.2.1
  have hv : round49 (contrast 6 θ (raster 6 figureA)) = 6838851681012192 := by
    have hf : ⌊2^49 * contrast 6 θ (raster 6 figureA) + 1/2⌋ = 213714115031631 := by
      rw [Int.floor_eq_iff]
      constructor <;> norm_num <;> linarith
    rw [round49,hf]
    norm_num
  dsimp only
  rw [hv, ← trace_eq]
  exact rounding_check

end Exact
end Diffraction.Recovery
