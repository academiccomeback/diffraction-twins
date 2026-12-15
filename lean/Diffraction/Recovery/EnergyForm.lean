import Diffraction.Recovery.ContinuumTrial

/-!
# Affine combinations and the quadratic form
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Finset

variable {w h : ℕ} {u v : Potential} {a b : ℝ}

theorem SquareIntegrable.mul {f g : ℝ × ℝ → ℝ}
    (hf : SquareIntegrable f) (hg : SquareIntegrable g) :
    Integrable (fun z => f z * g z) cell := by
  refine (hf.2.add hg.2).mono' (hf.1.1.mul hg.1.1) (ae_of_all cell (fun z => ?_))
  change ‖f z * g z‖ ≤ f z ^ 2 + g z ^ 2
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith only [sq_nonneg (|f z|-|g z|), sq_abs (f z), sq_abs (g z),
    mul_nonneg (abs_nonneg (f z)) (abs_nonneg (g z))]

theorem SquareIntegrable.linear {f g : ℝ × ℝ → ℝ}
    (hf : SquareIntegrable f) (hg : SquareIntegrable g) (a b : ℝ) :
    SquareIntegrable (fun z => a * f z + b * g z) := by
  refine ⟨(hf.1.const_mul a).add (hg.1.const_mul b), ?_⟩
  have he := ((hf.2.const_mul (a^2)).add (hg.2.const_mul (b^2))).add
    ((hf.mul hg).const_mul (2*a*b))
  apply he.congr
  filter_upwards with z
  change a^2 * f z ^ 2 + b^2 * g z ^ 2 + 2*a*b*(f z*g z) = (a*f z+b*g z)^2
  ring

theorem SquareIntegrable.sub {f g : ℝ × ℝ → ℝ}
    (hf : SquareIntegrable f) (hg : SquareIntegrable g) :
    SquareIntegrable (fun z => f z - g z) := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using hf.linear hg 1 (-1)

theorem Along.linear {f g d e : ℝ → ℝ} (hf : Along f d) (hg : Along g e) (a b : ℝ) :
    Along (fun t => a * f t + b * g t) (fun t => a * d t + b * e t) := by
  refine ⟨(hf.1.const_mul a).add (hg.1.const_mul b), ?_⟩
  intro t ht
  have hle : volume.restrict (Set.Icc 0 t) ≤ edge :=
    Measure.restrict_mono_set _ (Set.Icc_subset_Icc_right ht.2)
  dsimp only
  rw [integral_add ((hf.1.const_mul a).mono_measure hle) ((hg.1.const_mul b).mono_measure hle),
    integral_const_mul, integral_const_mul, hf.2 t ht, hg.2 t ht]
  ring

theorem Along.sub {f g d e : ℝ → ℝ} (hf : Along f d) (hg : Along g e) :
    Along (fun t => f t - g t) (fun t => d t - e t) := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using hf.linear hg 1 (-1)

def combine (a b : ℝ) (u v : Potential) : Potential where
  value i j z := a * u.value i j z + b * v.value i j z
  dx i j z := a * u.dx i j z + b * v.dx i j z
  dy i j z := a * u.dy i j z + b * v.dy i j z

theorem Admissible.combine (hu : Admissible w h u) (hv : Admissible w h v) (hab : a+b = 1) :
    Admissible w h (combine a b u v) := by
  constructor
  · intro i hi j hj
    obtain ⟨fu,xu,yu⟩ := hu.square i hi j hj
    obtain ⟨fv,xv,yv⟩ := hv.square i hi j hj
    exact ⟨fu.linear fv _ _, xu.linear xv _ _, yu.linear yv _ _⟩
  · intro j hj
    filter_upwards [hu.horizontal j hj,hv.horizontal j hj] with y hy hy'
    refine ⟨fun i hi => (hy.along i hi).linear (hy'.along i hi) a b, ?_, ?_, ?_⟩
    · intro i hi
      simp only [Continuum.combine, hy.matchEdge i hi, hy'.matchEdge i hi]
    · simp only [Continuum.combine, hy.left, hy'.left, mul_zero, add_zero]
    · simpa only [Continuum.combine, hy.right, hy'.right, mul_one] using hab
  · intro i hi
    filter_upwards [hu.vertical i hi,hv.vertical i hi] with x hx hx'
    refine ⟨fun j hj => (hx.along j hj).linear (hx'.along j hj) a b, ?_⟩
    intro j hj
    simp only [Continuum.combine, hx.matchEdge j hj, hx'.matchEdge j hj]

def cellPair (u v : Potential) (i j : ℕ) : ℝ :=
  ∫ z, (u.dx i j z*v.dx i j z + u.dy i j z*v.dy i j z) ∂cell

def gradientPair (w h : ℕ) (σ : Conductivity) (u v : Potential) : ℝ :=
  ∑ j ∈ range h, ∑ i ∈ range w, σ i j * cellPair u v i j

theorem cellEnergy_combine (hu : Admissible w h u) (hv : Admissible w h v)
    {i j : ℕ} (hi : i < w) (hj : j < h) (a b : ℝ) :
    cellEnergy (combine a b u v) i j = a^2 * cellEnergy u i j + b^2 * cellEnergy v i j +
      2*a*b * cellPair u v i j := by
  obtain ⟨_,xu,yu⟩ := hu.square i hi j hj
  obtain ⟨_,xv,yv⟩ := hv.square i hi j hj
  have h₁ := (xu.2.add yu.2).const_mul (a^2)
  have h₂ := (xv.2.add yv.2).const_mul (b^2)
  have h₃ := ((xu.mul xv).add (yu.mul yv)).const_mul (2*a*b)
  simp only [Pi.add_apply] at h₁ h₂ h₃
  unfold cellEnergy cellPair
  simp_rw [← integral_const_mul]
  have h₄ := h₁.add h₂
  simp only [Pi.add_def] at h₄
  rw [← integral_add h₁ h₂, ← integral_add h₄ h₃]
  apply integral_congr_ae
  filter_upwards with z
  simp only [combine]
  ring

theorem energy_combine (σ : Conductivity) (hu : Admissible w h u) (hv : Admissible w h v)
    (a b : ℝ) :
    energy w h σ (combine a b u v) = a^2 * energy w h σ u + b^2 * energy w h σ v +
      2*a*b * gradientPair w h σ u v := by
  simp only [energy, gradientPair, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [cellEnergy_combine hu hv (mem_range.mp hi) (mem_range.mp hj)]
  ring

end Diffraction.Continuum

