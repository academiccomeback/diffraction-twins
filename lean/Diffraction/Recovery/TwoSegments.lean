import Diffraction.Recovery.BandMeasure

/-!
# Gluing the representations on two adjacent vertical segments
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Stokes
open MeasureTheory Filter

def stack (f g : ℝ → ℝ) (t : ℝ) : ℝ := if t ≤ 1 then f t else g (t-1)

variable {f g d e : ℝ → ℝ} {t : ℝ}

theorem seg_strict (a b : ℝ) : ∀ᵐ y ∂seg a b, a < y := by
  rw [seg,← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1

theorem stack_first (f g : ℝ → ℝ) (ht : t ≤ 1) : stack f g =ᵐ[seg 0 t] f :=
  (seg_ae 0 t).mono fun _ hy => if_pos (hy.2.trans ht)

theorem stack_last (f g : ℝ → ℝ) (t : ℝ) :
    stack f g =ᵐ[seg 1 t] fun y => g (y + (-1)) :=
  (seg_strict 1 t).mono fun _ hy => if_neg hy.not_ge

theorem stack_lower (hf : Integrable f edge) (g : ℝ → ℝ) (ht : t ≤ 1) :
    Integrable (stack f g) (seg 0 t) :=
  (hf.mono_measure (seg_mono le_rfl ht)).congr (stack_first f g ht).symm

theorem stack_upper (f : ℝ → ℝ) (hg : Integrable g edge) (ht : t ≤ 2) :
    Integrable (stack f g) (seg 1 t) := by
  have he := seg_move (a := 1) (b := t) (s := -1) (c := 0) (d := t-1) (by norm_num) rfl
  have hh := he.integrable_comp_of_integrable
    (hg.mono_measure (seg_mono le_rfl (show t-1 ≤ 1 by linarith)))
  exact hh.congr (stack_last f g t).symm

theorem stack_integrable (hf : Integrable f edge) (hg : Integrable g edge) :
    Integrable (stack f g) (seg 0 2) := by
  rw [seg_split zero_le_one one_le_two]
  exact (stack_lower hf g le_rfl).add_measure (stack_upper f hg le_rfl)

theorem stack_integral (hf : Integrable f edge) (hg : Integrable g edge) (ht : t ∈ Set.Icc (1:ℝ) 2) :
    (∫ y, stack f g y ∂seg 0 t) = (∫ y, f y ∂edge) + (∫ y, g y ∂seg 0 (t-1)) := by
  rw [seg_split zero_le_one ht.1,integral_add_measure (stack_lower hf g le_rfl) (stack_upper f hg ht.2),
    integral_congr_ae (stack_first f g le_rfl),integral_congr_ae (stack_last f g t),
    move_integral (s := -1) (a := 1) (b := t) (c := 0) (d := t-1) (by norm_num) rfl]
  rfl

theorem stack_square (f g : ℝ → ℝ) :
    (fun t => stack f g t ^ 2) = stack (fun t => f t ^ 2) (fun t => g t ^ 2) := by
  funext t
  unfold stack
  split <;> rfl

theorem stack_square_integral (hf : Integrable (fun t => f t ^ 2) edge)
    (hg : Integrable (fun t => g t ^ 2) edge) :
    (∫ y, stack f g y ^ 2 ∂seg 0 2) = (∫ y, f y ^ 2 ∂edge) + (∫ y, g y ^ 2 ∂edge) := by
  rw [stack_square,stack_integral hf hg ⟨one_le_two, le_rfl⟩,show (2:ℝ)-1 = 1 by norm_num]
  rfl

structure LongLine (f d : ℝ → ℝ) : Prop where
  integrable : Integrable d (seg 0 2)
  value : ∀ t ∈ Set.Icc (0:ℝ) 2, f t = f 0 + ∫ y, d y ∂seg 0 t

theorem glue (hf : Along f d) (hg : Along g e) (he : f 1 = g 0) :
    LongLine (stack f g) (stack d e) := by
  refine ⟨stack_integrable hf.1 hg.1, ?_⟩
  intro t ht
  rw [show stack f g 0 = f 0 from if_pos zero_le_one]
  by_cases h : t ≤ 1
  · rw [integral_congr_ae (stack_first d e h), show stack f g t = f t from if_pos h]
    exact hf.2 t ⟨ht.1,h⟩
  rw [stack_integral hf.1 hg.1 ⟨(not_le.mp h).le,ht.2⟩,
    show stack f g t = g (t-1) from if_neg h, ← add_assoc,
    ← show f 1 = f 0 + ∫ y, d y ∂edge from hf.2 1 ⟨zero_le_one,le_rfl⟩, he]
  exact hg.2 _ ⟨by linarith,by linarith [ht.2]⟩

theorem LongLine.diff (hf : LongLine f d) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    f b - f a = ∫ y, d y ∂seg a b := by
  have hi := hf.integrable
  rw [hf.value a ⟨ha,hab.trans hb⟩,hf.value b ⟨ha.trans hab,hb⟩,seg_split ha hab,
    integral_add_measure (hi.mono_measure (seg_mono le_rfl (hab.trans hb)))
      (hi.mono_measure (seg_mono ha hb))]
  ring

theorem LongLine.bound (hf : LongLine f d) (hd : Integrable (fun y => d y ^ 2) (seg 0 2))
    {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hb : a+s ≤ 2) :
    s * ((f (a+s)-f a)/s)^2 ≤ ∫ y, d y ^ 2 ∂seg a (a+s) := by
  let r := (f (a+s)-f a)/s
  have hi := hf.integrable.mono_measure (seg_mono ha hb)
  have h₁ := hi.const_mul (2*r)
  have h₂ : Integrable (fun _ : ℝ => r^2) (seg a (a+s)) := integrable_const _
  calc
    _ = ∫ y, (2*r*d y - r^2) ∂seg a (a+s) := by
      rw [integral_sub h₁ h₂,integral_const_mul,← hf.diff ha (le_add_of_nonneg_right hs.le) hb,
        seg,setIntegral_const,Measure.real,Real.volume_Icc,add_sub_cancel_left,
        ENNReal.toReal_ofReal hs.le,smul_eq_mul]
      unfold r
      field_simp
      ring
    _ ≤ _ := by
      refine integral_mono (h₁.sub h₂) (hd.mono_measure (seg_mono ha hb)) fun y => ?_
      change 2*r*d y-r^2 ≤ d y ^ 2
      nlinarith only [sq_nonneg (r-d y)]

end Diffraction.Continuum.Stokes

