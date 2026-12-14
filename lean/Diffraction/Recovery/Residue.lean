import Diffraction.Recovery.Parity
import Mathlib.Tactic.LinearCombination

/-!
# The leading harmonic modulo the cosine denominator

The recurrence is valid for every integer `B ≥ 2`. The single-edit
detector uses `B = 8`, so the four-unit bound on a correlation
difference is strictly smaller than this modulus.
-/
set_option autoImplicit false
namespace Diffraction.Recovery
open Finset
open scoped ComplexConjugate

def harmonic (B : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n+2 => harmonic B (n+1) - B^2 * harmonic B n

theorem harmonic_congr (B : ℤ) (n : ℕ) : B ∣ harmonic B (n+1) - 1 := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [harmonic,sub_right_comm]
    exact dvd_sub ih (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)

theorem harmonic_eval {z : ℂ} {B : ℤ} (hu : z * conj z = 1) (hc : B * (z+conj z) = 1)
    (n : ℕ) : (harmonic B n : ℂ) = B^n * (z^n + conj z ^ n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [harmonic]; ring
  | one => simpa [harmonic] using hc.symm
  | more n ih ih' =>
    rw [harmonic, Int.cast_sub, Int.cast_mul, Int.cast_pow, ih', ih]
    linear_combination
      (B:ℂ)^(n+2) * (z^n + conj z^n) * hu -
      (B:ℂ)^(n+1) * (z^(n+1) + conj z^(n+1)) * hc

private theorem sum_scaled {α : Type*} {s : Finset α} {j : α → ℕ} {n : ℕ}
    (hj : ∀ i ∈ s, j i ≤ n) (c : α → ℤ) (b : ℤ)
    {B : ℤ} {z : ℂ} (hu : z * conj z = 1) (hc : B * (z+conj z) = 1)
    (he : (b : ℂ) + ∑ i ∈ s, (c i : ℂ) * (z^(j i) + conj z ^ (j i)) = 0) :
    B^n * b + ∑ i ∈ s, c i * harmonic B (j i) * B^(n-j i) = 0 := by
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_zero, ← mul_zero ((B:ℂ)^n), ← he]
  simp only [Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_pow,harmonic_eval hu hc,
    mul_add ((B:ℂ)^n) (b:ℂ),mul_sum]
  rw [add_right_inj]
  apply sum_congr rfl
  intro i hi
  conv_rhs => rw [← Nat.add_sub_of_le (hj i hi), pow_add]
  ring

/-- A nonempty set of distinct positive frequencies with nonzero
coefficients of magnitude below `B` cannot cancel an integer constant. -/
theorem leading_residue {α : Type*} (s : Finset α) (hs : s.Nonempty) (j : α → ℕ)
    (hj : ∀ i ∈ s, 0 < j i) (hinj : Set.InjOn j ↑s) (c : α → ℤ) (b : ℤ)
    {B : ℤ} (hn : ∀ i ∈ s, c i ≠ 0 ∧ |c i| < B)
    {z : ℂ} (hu : z * conj z = 1) (hc : B * (z+conj z) = 1) :
    (b : ℂ) + ∑ i ∈ s, (c i : ℂ) * (z^(j i) + conj z ^ (j i)) ≠ 0 := by
  classical
  intro he
  obtain ⟨a,ha,hmax⟩ := exists_max_image s j hs
  have hpos := hj a ha
  have hscl := sum_scaled hmax c b hu hc he
  rw [← add_sum_erase _ _ ha, Nat.sub_self, pow_zero, mul_one] at hscl
  have hrest : B ∣ ∑ i ∈ s.erase a, c i * harmonic B (j i) * B^(j a-j i) := by
    apply dvd_sum
    intro i hi
    obtain ⟨hne,hi⟩ := mem_erase.mp hi
    have hlt : j i < j a := lt_of_le_of_ne (hmax i hi) (fun e => hne (hinj hi ha e))
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have hfirst : B ∣ B^(j a) * b := dvd_mul_of_dvd_left (dvd_pow_self _ hpos.ne') _
  have hlast : B ∣ c a * harmonic B (j a) := by
    rw [add_left_comm] at hscl
    rw [eq_neg_of_add_eq_zero_left hscl]
    exact dvd_neg.mpr (dvd_add hfirst hrest)
  have hcong : B ∣ harmonic B (j a)-1 := by
    simpa only [Nat.sub_add_cancel hpos] using harmonic_congr B (j a-1)
  have hdiv : B ∣ c a := by
    have h := dvd_sub hlast (dvd_mul_of_dvd_right hcong (c a))
    rwa [mul_sub,mul_one,sub_sub_cancel] at h
  obtain ⟨hne,hsmall⟩ := hn a ha
  have hsmall' := hsmall.trans_le (le_abs_self B)
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hsmall'
  exact hne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by exact_mod_cast hsmall'))

end Diffraction.Recovery
