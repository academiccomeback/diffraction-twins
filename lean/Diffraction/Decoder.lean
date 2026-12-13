import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! An exactly invertible two-exposure experiment. The detector point is
fixed. q(n) = 2^n (z^n + z^(-n)) for 2(z+1/z)=1. Store the largest
index at the head of a bit list. The reference occupies index zero. -/
set_option autoImplicit false
namespace Diffraction.Decoder

def q : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n+2 => q (n+1) - 4 * q n

theorem odd_q (n : ℕ) : q (n+1) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [q]
    omega

def code : List Bool → ℤ
  | [] => 0
  | b :: bs => 2 * code bs + (if b then q (bs.length + 1) else 0)

def readBits : ℕ → ℤ → List Bool
  | 0, _ => []
  | n+1, m =>
    let b := decide (m % 2 = 1)
    b :: readBits n ((m - (if b then q (n+1) else 0)) / 2)

theorem decode (bs : List Bool) : readBits bs.length (code bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, readBits, code]
    have parity : decide ((2 * code bs + (if b then q (bs.length+1) else 0)) % 2 = 1) = b := by
      have := odd_q bs.length
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true, decide_eq_false_iff_not,
        decide_eq_true_eq] <;> omega
    simp only [parity, add_sub_cancel_right]
    rw [show 2 * code bs / 2 = code bs by omega, ih]

theorem injective_at_length {a b : List Bool} (hl : a.length = b.length)
    (he : code a = code b) : a = b := by
  calc
    a = readBits a.length (code a) := (decode a).symm
    _ = readBits b.length (code b) := by rw [hl,he]
    _ = b := decode b

section
variable {K : Type*} [CommRing K] (z w : K)

theorem harmonics (h : z*w = 1) (k : 2*(z+w) = 1) (n : ℕ) :
    (q n : K) = 2^n * (z^n + w^n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [q]; ring
  | one => simpa [q] using k.symm
  | more n ih ih' =>
    rw [q, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ih', ih]
    linear_combination
      4 * 2^n * (z^n + w^n) * h - 2 * 2^n * (z^(n+1) + w^(n+1)) * k

def wave (t : K) : List Bool → K
  | [] => 0
  | b :: bs => wave t bs + if b then t^(bs.length+1) else 0

theorem scale_code (h : z*w = 1) (k : 2*(z+w) = 1) (bs : List Bool) :
    (code bs : K) = 2^bs.length * (wave z bs + wave w bs) := by
  induction bs with
  | nil => simp [code, wave]
  | cons b bs ih =>
    cases b <;> simp only [code, wave, List.length_cons, Bool.false_eq_true,
      if_false, if_true, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_zero, ih, harmonics z w h k] <;> ring

theorem from_intensities (h : z*w = 1) (k : 2*(z+w) = 1) (bs : List Bool) :
    (code bs : K) = 2^bs.length *
      ((1+wave z bs)*(1+wave w bs) - wave z bs * wave w bs - 1) := by
  rw [scale_code z w h k]
  ring

end
#print axioms decode
#print axioms injective_at_length
#print axioms from_intensities
end Diffraction.Decoder
