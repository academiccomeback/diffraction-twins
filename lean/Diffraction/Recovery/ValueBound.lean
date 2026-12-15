import Diffraction.Recovery.EnergyForm

/-!
# Horizontal Poincaré estimate

The left electrode fixes the additive constant. For two competitors a
bound on the horizontal derivative of their difference therefore controls
the difference itself. Only finiteness of the constant is needed below.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Finset
open scoped ENNReal

theorem Along.partial_square {f d : ℝ → ℝ} (hf : Along f d)
    (hs : Integrable (fun x => d x ^ 2) edge) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (f t - f 0)^2 ≤ ∫ x, d x ^ 2 ∂edge := by
  let r := ∫ x in Set.Icc 0 t, d x
  have hle : volume.restrict (Set.Icc 0 t) ≤ edge :=
    Measure.restrict_mono_set _ (Set.Icc_subset_Icc_right ht.2)
  have hi := (hf.1.const_mul (2*r)).mono_measure hle
  have hc := (integrable_const (μ := edge) (r^2)).mono_measure hle
  rw [hf.2 t ht, add_sub_cancel_left]
  change r^2 ≤ _
  calc
    r^2 ≤ ∫ x in Set.Icc 0 t, (2*r*d x - r^2) := by
      rw [integral_sub hi hc, integral_const_mul, setIntegral_const, Measure.real, Real.volume_Icc,
        sub_zero, ENNReal.toReal_ofReal ht.1, smul_eq_mul]
      change r^2 ≤ 2*r*r - t*r^2
      nlinarith [mul_le_mul_of_nonneg_right ht.2 (sq_nonneg r)]
    _ ≤ ∫ x in Set.Icc 0 t, d x ^ 2 := by
      refine integral_mono (hi.sub hc) (hs.mono_measure hle) fun x => ?_
      change 2*r*d x-r^2 ≤ d x ^ 2
      nlinarith [sq_nonneg (r-d x)]
    _ ≤ _ := integral_mono_measure hle (ae_of_all _ fun _ => sq_nonneg _) hs

def factor : ℕ → ℝ
  | 0 => 1
  | i+1 => 2 + 2 * factor i

theorem factor_nonneg (i : ℕ) : 0 ≤ factor i := by
  induction i with
  | zero => simp [factor]
  | succ i ih => rw [factor]; positivity

variable {w h i j : ℕ} {u v : Potential}

def rowSize (w : ℕ) (u v : Potential) (j : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range w, ∫ x, (u.dx k j (x,y) - v.dx k j (x,y))^2 ∂edge

theorem value_point (hi : i < w) {y : ℝ} (hu : Horizontal w u j y) (hv : Horizontal w v j y)
    (hd : ∀ k < w, Integrable (fun x => (u.dx k j (x,y) - v.dx k j (x,y))^2) edge)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (u.value i j (t,y) - v.value i j (t,y))^2 ≤ factor i * rowSize w u v j y := by
  induction i generalizing t with
  | zero =>
    have he := ((hu.along _ hi).sub (hv.along _ hi)).partial_square (hd _ hi) ht
    simp only [hu.left,hv.left,sub_zero] at he
    rw [factor, one_mul]
    exact he.trans <| single_le_sum (f := fun k => ∫ x, (u.dx k j (x,y) - v.dx k j (x,y))^2 ∂edge)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (mem_range.mpr hi)
  | succ i ih =>
    have he := ((hu.along _ hi).sub (hv.along _ hi)).partial_square (hd _ hi) ht
    have ha := ih (by omega) (t := 1) ⟨zero_le_one,le_rfl⟩
    rw [hu.matchEdge i hi,hv.matchEdge i hi] at ha
    have hb := he.trans (show _ ≤ rowSize w u v j y from
      single_le_sum (f := fun k => ∫ x, (u.dx k j (x,y) - v.dx k j (x,y))^2 ∂edge)
        (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (mem_range.mpr hi))
    rw [factor]
    nlinarith only [ha,hb, sq_nonneg ((u.value (i+1) j (t,y)-v.value (i+1) j (t,y)) -
      2*(u.value (i+1) j (0,y)-v.value (i+1) j (0,y)))]

theorem value_control (hu : Admissible w h u) (hv : Admissible w h v) (hi : i < w) (hj : j < h) :
    (∫ z, (u.value i j z - v.value i j z)^2 ∂cell) ≤
      factor i * (∑ k ∈ range w, ∫ z, (u.dx k j z - v.dx k j z)^2 ∂cell) := by
  have hval := ((hu.square i hi j hj).1.sub (hv.square i hi j hj).1).2
  have hdx (k) (hk : k < w) :=
    ((hu.square k hk j hj).2.1.sub (hv.square k hk j hj).2.1).2
  have hline : ∀ᵐ y ∂edge, ∀ k < w,
      Integrable (fun x => (u.dx k j (x,y) - v.dx k j (x,y))^2) edge :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun hk => (hdx k hk).prod_left_ae
  have hr : Integrable (rowSize w u v j) edge :=
    integrable_finsetSum _ fun k hk => (hdx k (mem_range.mp hk)).integral_prod_right
  rw [integral_prod_symm _ hval]
  calc
    _ ≤ ∫ y, factor i * rowSize w u v j y ∂edge := by
      refine integral_mono_ae hval.integral_prod_right (hr.const_mul _) ?_
      filter_upwards [hline,hu.horizontal j hj,hv.horizontal j hj,hval.prod_left_ae]
        with y hy hyu hyv hiy
      have he : ∀ᵐ t ∂edge, t ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
      have ec := integral_mono_ae hiy (integrable_const (factor i * rowSize w u v j y))
        (he.mono fun _ ht => value_point hi hyu hyv hy ht)
      simpa only [integral_const,probReal_univ,one_smul] using ec
    _ = _ := by
      rw [integral_const_mul]
      unfold rowSize
      rw [integral_finsetSum _ (fun k hk => (hdx k (mem_range.mp hk)).integral_prod_right)]
      exact congrArg (factor i * ·) (sum_congr rfl fun k hk =>
        (integral_prod_symm _ (hdx k (mem_range.mp hk))).symm)

end Diffraction.Continuum

