import Diffraction.Recovery.Image
import Mathlib.Tactic.FieldSimp

/-!
# Theorem 9. Recovering a rectangle from two power measurements

We use the actual continuous Fourier intensity. Multiplication by the
unit complex number `exp(i θ)` moves the external reference to index
zero and each site `(x,y)` to index `1+x+w*y`. The two powers are
unchanged. The previous parity decoder then recovers every pixel.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery
open Diffraction.General
open scoped Real ComplexConjugate

/-- Reference point just to the left of the first cell. -/
def indexZero : XY := dot (-1) 0 1

/-- Reduced intensity in the single direction used by Theorem 9. -/
def rayPower (w : ℕ) (θ : ℝ) (p : XY) : ℝ :=
  intensity p (θ / (2 * π)) (w * θ / (2 * π))

def contrast (w : ℕ) (θ : ℝ) (p : XY) : ℝ :=
  rayPower w θ (p+indexZero) - rayPower w θ p - 1

/-- The integer input to the parity recursion. The floor changes nothing
for the exact readings, including negative contrasts. -/
def scaledCode (w h : ℕ) (alone together : ℝ) : ℤ :=
  ⌊(2 : ℝ)^(w*h) * (together - alone - 1)⌋

def decodeImage (w h : ℕ) (alone together : ℝ) : XY :=
  raster w (Decoder.readBits (w*h) (scaledCode w h alone together))

def root (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private def normalized (w : ℕ) (θ : ℝ) (p : XY) : ℂ :=
  root θ * fourierEval (θ / (2 * π)) (w * θ / (2 * π)) p

theorem root_norm (θ : ℝ) : root θ * conj (root θ) = 1 := by
  rw [Complex.mul_conj, ← Complex.sq_norm, root, Complex.norm_exp_ofReal_mul_I]
  simp

theorem root_cos {θ : ℝ} (hc : Real.cos θ = 1/4) :
    2 * (root θ + conj (root θ)) = 1 := by
  rw [Complex.add_conj, root, Complex.exp_ofReal_mul_I_re, hc]
  norm_num

private theorem normalized_add (w : ℕ) (θ : ℝ) (a b : XY) :
    normalized w θ (a+b) = normalized w θ a + normalized w θ b := by
  rw [normalized, map_add, mul_add]
  rfl

private theorem normalized_square (w : ℕ) (θ : ℝ) (p : XY) :
    (rayPower w θ p : ℂ) = normalized w θ p * conj (normalized w θ p) := by
  rw [normalized, map_mul, mul_mul_mul_comm, root_norm, one_mul, Complex.mul_conj,
    ← Complex.sq_norm]
  rfl

private theorem normalized_dot (w : ℕ) (θ : ℝ) (x y : ℤ) :
    normalized w θ (dot x y 1) =
      Complex.exp ((1 + (x : ℂ) + w * y) * ((θ : ℂ) * Complex.I)) := by
  change root θ * amplitude (dot x y 1) _ _ = _
  rw [amplitude_dot, Int.cast_one, one_mul, root, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

private theorem normalized_indexZero (w : ℕ) (θ : ℝ) : normalized w θ indexZero = 1 := by
  simp [indexZero, normalized_dot]

private theorem normalized_pixel (w n : ℕ) (θ : ℝ) :
    normalized w θ (pixel w n) = root θ ^ (n+1) := by
  rw [pixel, normalized_dot, root, ← Complex.exp_nat_mul]
  have he : (1 : ℂ) + (↑(n%w : ℕ) : ℂ) + w * (↑(n/w : ℕ) : ℂ) = ↑(n+1 : ℕ) := by
    rw [add_assoc, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, Nat.cast_add, Nat.cast_one,
      add_comm]
  rw [Int.cast_natCast, Int.cast_natCast, he]

private theorem normalized_raster (w : ℕ) (θ : ℝ) (bs : List Bool) :
    normalized w θ (raster w bs) = Decoder.wave (root θ) bs := by
  induction bs with
  | nil => simp [raster, normalized, Decoder.wave]
  | cons b bs ih =>
    rw [raster, normalized_add, ih, Decoder.wave]
    cases b
    · simp [normalized]
    · simp [normalized_pixel]

private theorem conjugate_wave (z : ℂ) (bs : List Bool) :
    conj (Decoder.wave z bs) = Decoder.wave (conj z) bs := by
  induction bs with
  | nil => simp [Decoder.wave]
  | cons b bs ih => cases b <;> simp [Decoder.wave, ih]

theorem raster_readings (w : ℕ) (θ : ℝ) (bs : List Bool) :
    (rayPower w θ (raster w bs) : ℂ) =
        Decoder.wave (root θ) bs * conj (Decoder.wave (root θ) bs) ∧
    (rayPower w θ (raster w bs + indexZero) : ℂ) =
        (Decoder.wave (root θ) bs + 1) * conj (Decoder.wave (root θ) bs + 1) := by
  rw [normalized_square, normalized_square, normalized_add, normalized_indexZero, normalized_raster]
  exact ⟨rfl,rfl⟩

theorem raster_contrast (w : ℕ) {θ : ℝ} (hc : Real.cos θ = 1/4) (bs : List Bool) :
    (2 : ℝ)^bs.length * contrast w θ (raster w bs) = (Decoder.code bs : ℝ) := by
  apply Complex.ofReal_injective
  rw [contrast, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_intCast,
    normalized_square, normalized_square, normalized_add, normalized_indexZero,
    normalized_raster, add_comm _ (1 : ℂ), map_add, map_one, conjugate_wave,
    Decoder.from_intensities (root θ) (conj (root θ)) (root_norm θ) (root_cos hc)]

private theorem wave_bound {z : ℂ} (hz : ‖z‖ = 1) (bs : List Bool) :
    ‖Decoder.wave z bs‖ ≤ bs.length := by
  induction bs with
  | nil => simp [Decoder.wave]
  | cons b bs ih =>
    rw [Decoder.wave, List.length_cons, Nat.cast_add, Nat.cast_one]
    apply le_trans (norm_add_le _ _)
    apply add_le_add ih
    cases b <;> simp [norm_pow, hz]

/-- The reference cross term of an N-site image lies between -2N and 2N. -/
theorem contrast_bound (w : ℕ) (θ : ℝ) (bs : List Bool) :
    |contrast w θ (raster w bs)| ≤ 2 * bs.length := by
  have h : (contrast w θ (raster w bs) : ℂ) =
      Decoder.wave (root θ) bs + conj (Decoder.wave (root θ) bs) := by
    rw [contrast, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one,
      normalized_square, normalized_square, normalized_add, normalized_indexZero,
      normalized_raster, map_add, map_one]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h, two_mul]
  apply le_trans (norm_add_le _ _)
  rw [Complex.norm_conj]
  have hn : ‖root θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  exact add_le_add (wave_bound hn bs) (wave_bound hn bs)

variable {w h : ℕ} {θ : ℝ} {p : XY}

/-- Exact equality, without rounding or an assumed integer oracle. -/
theorem scaled_contrast (hw : 0 < w) (hp : General.Binary p) (hb : InBox w h p)
    (hc : Real.cos θ = 1/4) :
    (2 : ℝ)^(w*h) * contrast w θ p = (Decoder.code (pixelBits w p (w*h)) : ℝ) := by
  have he := raster_contrast w hc (pixelBits w p (w*h))
  rw [pixelBits_length, raster_bits hw hp hb] at he
  exact he

/-- Theorem 9. Two exact intensities at the frequency
`(θ/(2π), wθ/(2π))` recover every bit of every binary mask in the known box. -/
theorem theorem9 (hw : 0 < w) (hp : General.Binary p) (hb : InBox w h p)
    (hc : Real.cos θ = 1/4) :
    let alone := rayPower w θ p
    let together := rayPower w θ (p+indexZero)
    (2 : ℝ)^(w*h) * (together - alone - 1) = (scaledCode w h alone together : ℝ) ∧
    Decoder.readBits (w*h) (scaledCode w h alone together) = pixelBits w p (w*h) ∧
    decodeImage w h alone together = p := by
  have he := scaled_contrast hw hp hb hc
  have hz : scaledCode w h (rayPower w θ p) (rayPower w θ (p+indexZero)) =
      Decoder.code (pixelBits w p (w*h)) := by
    rw [scaledCode, ← contrast, he, Int.floor_intCast]
  have hd := Decoder.decode (pixelBits w p (w*h))
  rw [pixelBits_length] at hd
  dsimp only
  rw [decodeImage, hz, hd, raster_bits hw hp hb]
  exact ⟨he, rfl, rfl⟩

/-- A concrete admissible detector angle exists. -/
theorem parity_angle : Real.cos (Real.arccos (1/4)) = 1/4 :=
  Real.cos_arccos (by norm_num) (by norm_num)

end Diffraction.Recovery
