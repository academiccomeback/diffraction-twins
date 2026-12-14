import Diffraction.General.FourierGrid

/-!
# Finite nearest-candidate decoding

An observation is an arbitrary real-valued array. Distinct labels have
distinct outputs unless both are clean, when the output is `none`.
The guarantee below holds for *every* minimizer, including ties.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open Finset
open scoped Real

variable {ι α : Type*} [Fintype ι]

theorem meanSq_nonneg (f g : ι → ℝ) : 0 ≤ meanSq f g :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem rms_nonneg (f g : ι → ℝ) : 0 ≤ rms f g := Real.sqrt_nonneg _

@[simp] theorem rms_sq (f g : ι → ℝ) : rms f g ^ 2 = meanSq f g :=
  Real.sq_sqrt (meanSq_nonneg _ _)

theorem rms_comm (f g : ι → ℝ) : rms f g = rms g f := by
  simp only [rms, meanSq, sub_sq_comm (f _) (g _)]

/-- If `g` is as close to the reading as `f`, then their separation is
at most twice the RMS error relative to `f`. -/
theorem rms_le_twice {f g y : ι → ℝ} (hg : rms y g ≤ rms y f) :
    rms f g ≤ 2 * rms y f := by
  have hb : meanSq f g ≤ 2 * (meanSq y f + meanSq y g) := by
    rw [meanSq, meanSq, meanSq, ← add_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (2*y i - f i - g i)]
  have he := pow_le_pow_left₀ (rms_nonneg y g) hg 2
  rw [rms_sq, rms_sq] at he
  have hp := rms_nonneg y f
  apply (Real.sqrt_le_iff).2
  rw [mul_pow, rms_sq]
  constructor <;> linarith

/-- The arithmetic midpoint realizes the half-distance obstruction. -/
theorem rms_midpoint (f g : ι → ℝ) :
    rms (fun i => (f i + g i) / 2) f = rms f g / 2 ∧
    rms (fun i => (f i + g i) / 2) g = rms f g / 2 := by
  have h (a b : ι → ℝ) : rms (fun i => (a i + b i) / 2) a = rms a b / 2 := by
    have he : meanSq (fun i => (a i + b i) / 2) a = meanSq a b / 2^2 := by
      rw [meanSq, meanSq, div_right_comm]
      congr 1
      rw [sum_div]
      exact sum_congr rfl fun i _ => by ring
    rw [rms, he, Real.sqrt_div (meanSq_nonneg _ _), Real.sqrt_sq (by norm_num)]
    rfl
  refine ⟨h f g, ?_⟩
  simpa only [add_comm (g _) (f _), rms_comm g f] using h g f

open Classical in
/-- The two pristine labels share the output `none`; a changed label
retains all of its source and edit information in `some`. -/
def report (clean : α → Prop) (a : α) : Option α :=
  if clean a then none else some a

@[simp] theorem report_clean {clean : α → Prop} {a : α} (ha : clean a) :
    report clean a = none := by simp [report, ha]

@[simp] theorem report_changed {clean : α → Prop} {a : α} (ha : ¬ clean a) :
    report clean a = some a := by simp [report, ha]

theorem report_nearest {signal : α → ι → ℝ} {clean : α → Prop} {a b : α} {reading : ι → ℝ}
    (hsep : ∀ c, a ≠ c → ¬(clean a ∧ clean c) →
      2 * rms reading (signal a) < rms (signal a) (signal c))
    (hnear : rms reading (signal b) ≤ rms reading (signal a)) :
    report clean b = report clean a := by
  by_cases hab : a = b
  · rw [hab]
  by_cases hc : clean a ∧ clean b
  · rw [report_clean hc.1, report_clean hc.2]
  exact False.elim ((hsep b hab hc).not_ge (rms_le_twice hnear))

variable [Fintype α] [Nonempty α]

private theorem exists_nearest (signal : α → ι → ℝ) (reading : ι → ℝ) :
    ∃ b : α, ∀ a, rms reading (signal b) ≤ rms reading (signal a) := by
  obtain ⟨b,_,hb⟩ := exists_min_image univ (fun a => rms reading (signal a)) univ_nonempty
  exact ⟨b, fun a => hb a (mem_univ _)⟩

/-- Choose a nearest point from the finite family. Ties may be broken arbitrarily. -/
def nearest (signal : α → ι → ℝ) (reading : ι → ℝ) : α :=
  Classical.choose (exists_nearest signal reading)

theorem nearest_le (signal : α → ι → ℝ) (reading : ι → ℝ) (a : α) :
    rms reading (signal (nearest signal reading)) ≤ rms reading (signal a) :=
  Classical.choose_spec (exists_nearest signal reading) a

/-- The finite nearest-candidate decoder with one common clean outcome. -/
def decode (signal : α → ι → ℝ) (clean : α → Prop) (reading : ι → ℝ) : Option α :=
  report clean (nearest signal reading)

theorem decode_correct {signal : α → ι → ℝ} {clean : α → Prop} {k : ℕ}
    (hsep : ∀ a b, a ≠ b → ¬(clean a ∧ clean b) → √2 * k < rms (signal a) (signal b))
    {a : α} {reading : ι → ℝ} (hnoise : rms reading (signal a) ≤ (k : ℝ) / √2) :
    decode signal clean reading = report clean a := by
  apply report_nearest _ (nearest_le signal reading a)
  intro b hab hc
  apply lt_of_le_of_lt _ (hsep a b hab hc)
  calc
    2 * rms reading (signal a) ≤ 2 * ((k : ℝ) / √2) := by linarith
    _ = √2 * k := by
      rw [← mul_div_assoc, div_eq_iff (by positivity)]
      rw [mul_right_comm, ← sq, Real.sq_sqrt (by norm_num)]

end Diffraction.General
