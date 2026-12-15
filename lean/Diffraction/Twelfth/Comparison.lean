import Diffraction.Twelfth.Exact

set_option autoImplicit false
namespace Diffraction.Twelfth
open Enumeration.Manifest Enumeration.Grid Recovery Finset
open scoped Real

/-! Decide inequalities on integer pairs representing a + b√3.
The coefficients are signed. Squaring is used only after checking signs. -/

def nonnegative (x : Level) : Bool :=
  if 0 ≤ x.2 then decide (0 ≤ x.1 ∨ x.1^2 ≤ 3*x.2^2)
  else decide (0 ≤ x.1 ∧ 3*x.2^2 ≤ x.1^2)

theorem value_sub (x y : Level) : value (x-y) = value x - value y := by
  simp [value]
  ring

theorem nonnegative_sound {x : Level} (h : nonnegative x = true) : 0 ≤ value x := by
  have ht : ((x.2:ℝ)*√3)^2 = 3*(x.2:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num),mul_comm]
  unfold value
  unfold nonnegative at h
  split at h
  next hb =>
    have hp : (0:ℝ) ≤ x.2 := by exact_mod_cast hb
    rcases of_decide_eq_true h with ha|ha
    · exact add_nonneg (by exact_mod_cast ha) (by positivity)
    have hl : -(x.1:ℝ) ≤ (x.2:ℝ)*√3 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [neg_sq,ht]
      exact_mod_cast ha
    linarith only [hl]
  next _ =>
    obtain ⟨ha,hb⟩ := of_decide_eq_true h
    have hl : -((x.2:ℝ)*√3) ≤ (x.1:ℝ) := by
      apply le_of_sq_le_sq _ (by exact_mod_cast ha)
      rw [neg_sq,ht]
      exact_mod_cast hb
    linarith only [hl]

def step : Level := (9,-5)
noncomputable def gap : ℝ := 9-5*√3

theorem value_step : value step = gap := by
  norm_num [step,value,gap,sub_eq_add_neg]

theorem gap_range : 33974/100000 < gap ∧ gap < 33975/100000 := by
  have h : 1.73205 < √3 ∧ √3 < 1.732052 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]
      norm_num
    · rw [Real.sqrt_lt (by norm_num) (by norm_num)]
      norm_num
  unfold gap
  constructor <;> linarith

theorem gap_pos : 0 < gap := lt_trans (by norm_num) gap_range.1

def far (x y : Level) : Bool :=
  nonnegative (x-y-step) || nonnegative (y-x-step)

def near (x y : Level) : Bool :=
  nonnegative (step-(x-y)) && nonnegative (step-(y-x))

theorem far_sound {x y : Level} (h : far x y = true) : gap ≤ |value x-value y| := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · have he := nonnegative_sound h
    rw [value_sub,value_step,value_sub,sub_nonneg] at he
    exact he.trans (le_abs_self _)
  · have he := nonnegative_sound h
    rw [value_sub,value_step,value_sub,sub_nonneg] at he
    rw [abs_sub_comm]
    exact he.trans (le_abs_self _)

theorem near_sound {x y : Level} (h : near x y = true) : |value x-value y| ≤ gap := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := nonnegative_sound h1
  have h₂ := nonnegative_sound h2
  rw [value_sub,value_step,value_sub,sub_nonneg] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩

end Diffraction.Twelfth
