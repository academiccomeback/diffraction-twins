import Diffraction.Recovery.EnergyForm

/-!
# Weak convergence from an almost everywhere limit and a uniform L² bound

Clip the product at a fixed multiple of the square of the test function.
Dominated convergence applies to the clip, and Young's inequality makes
the remaining contribution arbitrarily small.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Filter Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}

theorem abs_product_le (a b : ℝ) : |a*b| ≤ a^2+b^2 := by
  rw [abs_mul]
  nlinarith only [sq_nonneg (|a|-|b|), sq_abs a, sq_abs b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]

theorem product_integrable (hf : Integrable f μ) (hg : Integrable g μ)
    (hf' : Integrable (fun x => f x ^ 2) μ) (hg' : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ := by
  refine (hf'.add hg').mono' (hf.1.mul hg.1) (ae_of_all μ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_product_le _ _

theorem paired_le (hf : Integrable f μ) (hg : Integrable g μ)
    (hf' : Integrable (fun x => f x ^ 2) μ) (hg' : Integrable (fun x => g x ^ 2) μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤ (∫ x, f x ^ 2 ∂μ) + (∫ x, g x ^ 2 ∂μ) := by
  rw [← integral_add hf' hg']
  apply le_trans (norm_integral_le_integral_norm _)
  refine integral_mono (product_integrable hf hg hf' hg').norm (hf'.add hg') (fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_product_le _ _

private theorem clip_estimate (a b c : ℝ) {δ : ℝ} (hd : 0 < δ) :
    |a*(b-c)| ≤ min |a*(b-c)| (a^2/(2*δ)) + δ*(b^2+c^2) := by
  rcases le_total |a*(b-c)| (a^2/(2*δ)) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right h, ← sub_le_iff_le_add, le_div_iff₀ (by positivity), abs_mul]
  nlinarith only [sq_nonneg (|a|-δ*|b-c|), sq_nonneg (δ*(b+c)),
    sq_abs a, congrArg (fun t : ℝ => δ^2*t) (sq_abs (b-c))]

theorem weak_pair {G : ℕ → α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hG : ∀ n, Integrable (G n) μ)
    (hf' : Integrable (fun x => f x ^ 2) μ) (hg' : Integrable (fun x => g x ^ 2) μ)
    (hG' : ∀ n, Integrable (fun x => G n x ^ 2) μ)
    {C : ℝ} (hC : ∀ n, (∫ x, G n x ^ 2 ∂μ) ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, f x * G n x ∂μ) atTop (𝓝 (∫ x, f x*g x ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K := C + (∫ x, g x ^ 2 ∂μ) + 1
  have hc : 0 ≤ C := le_trans (integral_nonneg fun _ => sq_nonneg _) (hC 0)
  have hk : 0 < K := add_pos_of_nonneg_of_pos (add_nonneg hc
    (integral_nonneg fun _ => sq_nonneg _)) zero_lt_one
  let δ := (ε/2)/K
  have hd : 0 < δ := by unfold δ; positivity
  let F (n : ℕ) (x : α) := f x * (G n x - g x)
  let T (x : α) := f x ^ 2 / (2*δ)
  let R (n : ℕ) (x : α) := min |F n x| (T x)
  have hF (n : ℕ) : Integrable (F n) μ := by
    simp only [F,mul_sub]
    exact (product_integrable hf (hG n) hf' (hG' n)).sub (product_integrable hf hg hf' hg')
  have hT : Integrable T μ := hf'.div_const _
  have hm (n : ℕ) : AEStronglyMeasurable (R n) μ := ((hF n).abs.aemeasurable.min hT.aemeasurable).aestronglyMeasurable
  have hr (n : ℕ) : ∀ᵐ x ∂μ, ‖R n x‖ ≤ T x := by
    apply ae_of_all
    intro x
    have hp : 0 ≤ T x := by unfold T; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ R n x from le_min (abs_nonneg _) hp)]
    exact min_le_right _ _
  have hzero : Tendsto (fun n => ∫ x, R n x ∂μ) atTop (𝓝 (∫ _ : α, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence T hm hT hr
    filter_upwards [hlim] with x hx
    have ht := ((hx.sub_const (g x)).const_mul (f x)).abs.min
      (tendsto_const_nhds (x := T x))
    simpa only [R,F,sub_self,mul_zero,abs_zero,min_eq_left
      (show 0 ≤ T x from by unfold T; positivity)] using ht
  rw [integral_zero] at hzero
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hzero.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N,fun n hn => ?_⟩
  have eq : (∫ x, f x * G n x ∂μ) - (∫ x, f x*g x ∂μ) = ∫ x, F n x ∂μ := by
    rw [← integral_sub (product_integrable hf (hG n) hf' (hG' n))
      (product_integrable hf hg hf' hg')]
    simp only [F,mul_sub]
  rw [dist_eq_norm,eq]
  have hi := hT.mono' (hm n) (hr n)
  have hj := ((hG' n).add hg').const_mul δ
  simp only [Pi.add_apply] at hj
  calc
    _ ≤ ∫ x, ‖F n x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (R n x + δ * (G n x ^ 2 + g x ^ 2)) ∂μ := by
      refine integral_mono (hF n).norm (hi.add hj) (fun x => ?_)
      rw [Real.norm_eq_abs]
      exact clip_estimate _ _ _ hd
    _ < ε := by
      rw [integral_add hi hj, integral_const_mul, integral_add (hG' n) hg']
      have hbound := mul_le_mul_of_nonneg_left
        (show (∫ x, G n x ^ 2 ∂μ) + (∫ x, g x ^ 2 ∂μ) ≤ K by unfold K; linarith [hC n]) hd.le
      have he : δ*K = ε/2 := div_mul_cancel₀ _ hk.ne'
      linarith only [hN n hn,hbound,he]

end Diffraction.Continuum

