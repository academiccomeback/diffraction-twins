import Diffraction.Recovery.Windows
import Diffraction.Recovery.WeakPair

/-!
# Weak convergence of a forward difference across an interface
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Stokes
open MeasureTheory Filter Topology

def spacing (n : ℕ) : ℝ := (1/2:ℝ)^n
theorem spacing_pos (n : ℕ) : 0 < spacing n := by unfold spacing; positivity
theorem spacing_le (n : ℕ) : spacing n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem spacing_limit : Tendsto spacing atTop (𝓝[≠] (0:ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    Eventually.of_forall (fun n => (spacing_pos n).ne')⟩

variable {f g d e b : ℝ → ℝ}

theorem step_limit (hf : Along f d) (g : ℝ → ℝ) :
    ∀ᵐ y ∂edge, Tendsto (fun n => step (spacing n) (stack f g) y) atTop (𝓝 (d y)) := by
  filter_upwards [edge_interior,hf.derivative] with y hy hd
  have hd' : HasDerivAt (stack f g) (d y) y := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hy.2] with x hx
    exact if_pos hx.le
  have hh := (hasDerivAt_iff_tendsto_slope_zero.mp hd').comp spacing_limit
  simpa only [Function.comp_def,step,smul_eq_mul,div_eq_mul_inv,mul_comm] using hh

theorem LongLine.integrable_step (hf : LongLine f d) (n : ℕ) :
    Integrable (step (spacing n) f) edge ∧
      Integrable (fun x => step (spacing n) f x ^ 2) edge :=
  let hc := hf.step_continuous (spacing_pos n) (spacing_le n)
  ⟨hc.integrableOn_compact isCompact_Icc,(hc.pow 2).integrableOn_compact isCompact_Icc⟩

theorem paired_step (hf : Along f d) (hg : Along g e) (he : f 1 = g 0)
    (hd : Integrable (fun y => d y ^ 2) edge) (he' : Integrable (fun y => e y ^ 2) edge)
    (hb : Integrable b edge) (hb' : Integrable (fun y => b y ^ 2) edge) :
    Tendsto (fun n => ∫ y, b y * step (spacing n) (stack f g) y ∂edge) atTop
        (𝓝 (∫ y, b y * d y ∂edge)) ∧
    ∀ n, ‖∫ y, b y * step (spacing n) (stack f g) y ∂edge‖ ≤
      (∫ y, b y ^ 2 ∂edge) + ((∫ y, d y ^ 2 ∂edge) + (∫ y, e y ^ 2 ∂edge)) := by
  have hl := glue hf hg he
  have hi : Integrable (fun y => stack d e y ^ 2) (seg 0 2) := by
    rw [stack_square]
    exact stack_integrable hd he'
  have hh (n : ℕ) := hl.step_bound hi (spacing_pos n) (spacing_le n)
  constructor
  · exact weak_pair hb hf.1 (fun n => (hl.integrable_step n).1) hb' hd
      (fun n => (hl.integrable_step n).2) hh (step_limit hf g)
  · intro n
    rw [← stack_square_integral hd he']
    exact (paired_le hb (hl.integrable_step n).1 hb' (hl.integrable_step n).2).trans
      (add_le_add le_rfl (hh n))

end Diffraction.Continuum.Stokes

