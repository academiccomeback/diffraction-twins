import Diffraction.Recovery.SquareLimit

/-!
# Taking limits on horizontal and vertical lines

A pointwise limit initially exists almost everywhere. The integral
representation on each good line extends the convergence to every
point of its closed unit segment, in particular to the interfaces.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Filter Topology

structure LineLimit (F D : ℕ → ℝ → ℝ) : Prop where
  along : Along (limitValue F) (limitValue D)
  point : ∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto (fun n => F n t) atTop (𝓝 (limitValue F t))

theorem line_limit {F D : ℕ → ℝ → ℝ} (h : ∀ n, Along (F n) (D n))
    (hf : ∀ᵐ x ∂edge, Tendsto (fun n => F n x) atTop (𝓝 (limitValue F x)))
    (hd : ∀ᵐ x ∂edge, Tendsto (fun n => D n x) atTop (𝓝 (limitValue D x)))
    (hi : Integrable (limitValue D) edge)
    {b : ℝ → ℝ} (hb : Integrable b edge) (he : ∀ᵐ x ∂edge, ∀ n, D n x ^ 2 ≤ b x) :
    LineLimit F D := by
  have hInt (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      Tendsto (fun n => ∫ x in Set.Icc 0 t, D n x) atTop (𝓝 (∫ x in Set.Icc 0 t, limitValue D x)) := by
    have hle : volume.restrict (Set.Icc 0 t) ≤ edge :=
      Measure.restrict_mono_set _ (Set.Icc_subset_Icc_right ht.2)
    apply tendsto_integral_of_dominated_convergence (fun x => 1+b x)
      (fun n => ((h n).1.mono_measure hle).1) (((integrable_const (1:ℝ)).add hb).mono_measure hle)
    · intro n
      filter_upwards [he.filter_mono (ae_mono hle)] with x hx
      rw [Real.norm_eq_abs]
      nlinarith only [hx n, sq_nonneg (|D n x| - 1), sq_abs (D n x), sq_nonneg (D n x)]
    · exact hd.filter_mono (ae_mono hle)
  have he' : ∀ᵐ t ∂edge, t ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  obtain ⟨a,ha,hta⟩ := (hf.and he').exists
  have hzero : Tendsto (fun n => F n 0) atTop (𝓝 (limitValue F 0)) := by
    have h0 := ha.sub (hInt a hta)
    have eq (n : ℕ) : F n a - (∫ x in Set.Icc 0 a, D n x) = F n 0 := by
      rw [(h n).2 a hta, add_sub_cancel_right]
    simp_rw [eq] at h0
    exact tendsto_limitValue h0
  have hpoint (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      Tendsto (fun n => F n t) atTop (𝓝 (limitValue F 0 + ∫ x in Set.Icc 0 t, limitValue D x)) := by
    convert hzero.add (hInt t ht) using 1
    exact funext fun n => (h n).2 t ht
  exact ⟨⟨hi, fun t ht => (hpoint t ht).limUnder_eq⟩,
    fun t ht => tendsto_limitValue (hpoint t ht)⟩

theorem ae_horizontal {p : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂cell, p z) :
    ∀ᵐ y ∂edge, ∀ᵐ x ∂edge, p (x,y) :=
  Measure.ae_ae_of_ae_prod (p := fun z => p z.swap)
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

theorem horizontal_limit {F D : ℕ → PlaneFn} (hf : Rapid F) (hd : Rapid D)
    (h : ∀ᵐ y ∂edge, ∀ n, Along (fun x => F n (x,y)) (fun x => D n (x,y))) :
    ∀ᵐ y ∂edge, LineLimit (fun n x => F n (x,y)) (fun n x => D n (x,y)) := by
  obtain ⟨b,hb,he⟩ := hd.bound
  filter_upwards [h,ae_horizontal hf.tendsto,ae_horizontal hd.tendsto,
    hd.limit_square.1.prod_left_ae,hb.prod_left_ae,ae_horizontal he] with y h₁ h₂ h₃ h₄ h₅ h₆
  exact line_limit h₁ h₂ h₃ h₄ h₅ h₆

theorem vertical_limit {F D : ℕ → PlaneFn} (hf : Rapid F) (hd : Rapid D)
    (h : ∀ᵐ x ∂edge, ∀ n, Along (fun y => F n (x,y)) (fun y => D n (x,y))) :
    ∀ᵐ x ∂edge, LineLimit (fun n y => F n (x,y)) (fun n y => D n (x,y)) := by
  obtain ⟨b,hb,he⟩ := hd.bound
  filter_upwards [h,Measure.ae_ae_of_ae_prod hf.tendsto,Measure.ae_ae_of_ae_prod hd.tendsto,
    hd.limit_square.1.prod_right_ae,hb.prod_right_ae,Measure.ae_ae_of_ae_prod he] with x h₁ h₂ h₃ h₄ h₅ h₆
  exact line_limit h₁ h₂ h₃ h₄ h₅ h₆

end Diffraction.Continuum

