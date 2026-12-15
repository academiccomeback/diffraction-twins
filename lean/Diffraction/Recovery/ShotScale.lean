import Diffraction.Recovery.Poisson
import Diffraction.Family.Detector

/-!
# Noise scaling for every odd-height repeater

The bounds compare any two one-edit readings from opposite sources,
using the exact standard deviation for either true source. They imply
uniform constant-order behavior as the repeater gets larger at fixed gain.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery.Shot
open General

def noise (t I : ℝ) := Real.sqrt (∑' n : ℕ, (n/t - I)^2*pmf (t*I) n)

def stable (t Δ I : ℝ) :=
  Real.sqrt t / 4 ≤ Δ / noise t I ∧ Δ / noise t I ≤ 7*Real.sqrt t

private theorem level_range {s d : ℤ} (hs : 1 ≤ s) (hd : -(14*s+10) ≤ d ∧ d ≤ 14*s+10) :
    (7*(s:ℝ))^2 ≤ ((((s^2+(7*s+5)^2+1+d):ℤ)):ℝ) ∧
    ((((s^2+(7*s+5)^2+1+d):ℤ)):ℝ) ≤ (14*(s:ℝ))^2 := by
  have l : (7*s)^2 ≤ s^2+(7*s+5)^2+1+d := by nlinarith [hd.1,sq_nonneg s]
  have u : s^2+(7*s+5)^2+1+d ≤ (14*s)^2 := by nlinarith [hd.2]
  exact ⟨by exact_mod_cast l,by exact_mod_cast u⟩

private theorem stable_of_range {t Δ s I : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hΔ : 4*s ≤ Δ ∧ Δ ≤ 48*s) (h : (7*s)^2 ≤ I ∧ I ≤ (14*s)^2) :
    stable t Δ I := by
  have hl := Real.le_sqrt_of_sq_le h.1
  have hu := Real.sqrt_le_iff.mpr ⟨by linarith,h.2⟩
  have hp : 0 < Real.sqrt I := by linarith
  have hi := (sq_nonneg _).trans h.1
  unfold stable noise
  rw [deviation ht,Real.sqrt_div hi,div_div_eq_mul_div,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · have e : Real.sqrt I / 4 ≤ Δ := by linarith [hΔ.1]
    linarith [mul_le_mul_of_nonneg_right e (Real.sqrt_nonneg t)]
  have e : Δ ≤ 7*Real.sqrt I := by linarith [hΔ.2]
  linarith [mul_le_mul_of_nonneg_right e (Real.sqrt_nonneg t)]

theorem fixed_gain {t : ℝ} (ht : 0 < t) {r s : ℕ} (hr : Odd r) (hs : 0 < s)
    (x y i j : ℕ) :
    let a := intensity (Family.toggle (Family.A r s) x y) 0 (1/4)
    let b := intensity (Family.toggle (Family.B r s) i j) 0 (1/4)
    stable t |a-b| a ∧ stable t |a-b| b := by
  obtain ⟨d,hd,ea⟩ := Family.codes_A hr s x y
  obtain ⟨e,he,eb⟩ := Family.codes_B hr s i j
  have low := Family.theorem4 r s hr hs x y i j
  dsimp only
  rw [ea,eb] at low ⊢
  unfold Fault.codes at hd he
  have hd' : -(14*(s:ℤ)+10) ≤ d ∧ d ≤ 14*(s:ℤ)+10 := by omega
  have he' : -(14*(s:ℤ)+10) ≤ e ∧ e ≤ 14*(s:ℤ)+10 := by omega
  have se : 1 ≤ (s:ℤ) := by omega
  rw [← Int.cast_sub,add_sub_add_left_eq_sub] at low ⊢
  have l : 4*((s:ℤ):ℝ) ≤ |((d-e : ℤ):ℝ)| := by push_cast at *; linarith
  have u : |((d-e : ℤ):ℝ)| ≤ 48*((s:ℤ):ℝ) := by
    rw [abs_le]
    constructor
    · exact_mod_cast (show -(48*(s:ℤ)) ≤ d-e by omega)
    exact_mod_cast (show d-e ≤ 48*(s:ℤ) by omega)
  have sp : 0 < ((s:ℤ):ℝ) := by exact_mod_cast hs
  exact ⟨stable_of_range ht sp ⟨l,u⟩ (level_range se hd'),
    stable_of_range ht sp ⟨l,u⟩ (level_range se he')⟩

theorem fixed_budget {t budget : ℝ} (ht : 0 < t) {r s : ℕ} (hr : Odd r) (hs : 0 < s)
    (h : t * intensity (Family.A r s) 0 (1/4) ≤ budget) :
    t ≤ budget / (50*(s:ℝ)^2) := by
  rw [(Family.quarter_clean hr s).1] at h
  have h' : (50:ℝ)*s^2 ≤ (s:ℝ)^2+(7*s+5)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
  exact (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left h' ht.le).trans h)

theorem clean_count :
    HasSum (fun n : ℕ => (n:ℝ)*pmf (128*intensity (Family.A 3 3) 0 (1/4)) n) 87680 := by
  have e := Family.quarter_clean (r := 3) (by decide) 3
  rw [e.1]
  convert! mean (87680:ℝ) using 1
  norm_num

end Diffraction.Recovery.Shot

