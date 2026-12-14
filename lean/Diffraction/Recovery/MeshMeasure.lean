import Diffraction.Recovery.ContinuumTrial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Subdividing a unit square

These measure identities hold for arbitrary Lebesgue integrable fields.
The endpoints shared by adjacent segments have measure zero. Unlike
the identities for the measures, the trace conditions in the subsequent
gluing argument will be pointwise at both ends of each segment.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Mesh
open MeasureTheory Finset
open scoped ENNReal

def zoom (m a : ℕ) (x : ℝ) := (a+x)/m

def patch (m a b : ℕ) := Prod.map (zoom m a) (zoom m b)

variable {m a b : ℕ} {x y : ℝ}

theorem zoom_zero (m : ℕ) : zoom m 0 0 = 0 := by simp [zoom]

theorem zoom_end (hm : 0 < m) : zoom m (m-1) 1 = 1 := by
  have : (m : ℝ) ≠ 0 := by positivity
  simp [zoom,Nat.cast_sub hm,this]

theorem zoom_adjacent (m a : ℕ) : zoom m a 1 = zoom m (a+1) 0 := by
  simp [zoom]

theorem zoom_mono (hm : 0 < m) (a : ℕ) : StrictMono (zoom m a) :=
  fun _ _ h => div_lt_div_of_pos_right (add_lt_add_right h _) (by positivity)

theorem zoom_mem (ha : a < m) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    zoom m a x ∈ Set.Icc (0:ℝ) 1 := by
  have hm : 0 < m := by omega
  have ha' : (a : ℝ)+1 ≤ m := by exact_mod_cast ha
  have hx0 := hx.1
  exact ⟨by unfold zoom; positivity,
    (div_le_one (by positivity : (0:ℝ)<m)).mpr (le_trans (add_le_add_right hx.2 _) ha')⟩

theorem zoom_embedding (hm : 0 < m) (a : ℕ) : MeasurableEmbedding (zoom m a) :=
  Continuous.measurableEmbedding (by unfold zoom; fun_prop) (zoom_mono hm a).injective

theorem patch_embedding (hm : 0 < m) (a b : ℕ) : MeasurableEmbedding (patch m a b) :=
  (zoom_embedding hm a).prodMap (zoom_embedding hm b)

theorem map_zoom (hm : 0 < m) (a : ℕ) :
    (volume : Measure ℝ).map (zoom m a) = (m:ℝ≥0∞) • volume := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have hz : zoom m a = (fun x : ℝ => x*(m:ℝ)⁻¹) ∘ (fun x : ℝ => a+x) := by
    funext t
    simp [zoom,div_eq_mul_inv]
  rw [hz,← Measure.map_map (by fun_prop) (by fun_prop),map_add_left_eq_self,
    Real.map_volume_mul_right (inv_ne_zero hm'),inv_inv,abs_of_nonneg (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

theorem map_segment (hm : 0 < m) (a : ℕ) (x y : ℝ) :
    (volume.restrict (Set.Icc x y)).map (zoom m a) =
    (m : ℝ≥0∞) • volume.restrict (Set.Icc (zoom m a x) (zoom m a y)) := by
  rw [← Measure.restrict_smul,← map_zoom hm a,
    Measure.restrict_map (zoom_embedding hm a).measurable measurableSet_Icc]
  congr 2
  ext
  simp only [Set.mem_preimage, Set.mem_Icc, (zoom_mono hm a).le_iff_le]

theorem sum_edge (hm : 0 < m) :
    ∑ a ∈ range m, edge.map (zoom m a) = (m : ℝ≥0∞) • edge := by
  have upto (n : ℕ) :
      ∑ a ∈ range n, edge.map (zoom m a) =
        (m:ℝ≥0∞) • volume.restrict (Set.Ioc (0:ℝ) ((n:ℝ)/m)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,edge,map_segment hm,← restrict_Ioc_eq_restrict_Icc,
        ← smul_add,zoom,zoom,add_zero,Nat.cast_succ,
        ← Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Set.Ioc_union_Ioc_eq_Ioc (by positivity)
          (div_le_div_of_nonneg_right (by linarith) (by positivity))]
  rw [upto m,div_self (by positivity : (m:ℝ) ≠ 0),restrict_Ioc_eq_restrict_Icc]
  rfl

theorem sum_cell (hm : 0 < m) :
    ∑ a ∈ range m, ∑ b ∈ range m, cell.map (patch m a b) = (m:ℝ≥0∞)^2 • cell := by
  have hμ : Measure.sum (fun a : Fin m => edge.map (zoom m a)) = (m:ℝ≥0∞) • edge := by
    rw [Measure.sum_fintype,Fin.sum_univ_eq_sum_range (fun a => edge.map (zoom m a))]
    exact sum_edge hm
  calc
    _ = Measure.sum (fun ab : Fin m × Fin m =>
        (edge.map (zoom m ab.1)).prod (edge.map (zoom m ab.2))) := by
      rw [Measure.sum_fintype, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro a _
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro b _
      exact (Measure.map_prod_map edge edge (zoom_embedding hm a).measurable
        (zoom_embedding hm b).measurable).symm
    _ = _ := by
      rw [← Measure.prod_sum (fun a : Fin m => edge.map (zoom m a))
        (fun b : Fin m => edge.map (zoom m b)),hμ,Measure.prod_smul_right,
        Measure.prod_smul_left, smul_smul, pow_two]



theorem ae_edge_iff (hm : 0 < m) {p : ℝ → Prop} :
    (∀ᵐ t ∂edge, p t) ↔ ∀ a < m, ∀ᵐ t ∂edge, p (zoom m a t) := by
  have hm' : (m : ℝ≥0∞) ≠ 0 := by positivity
  conv_lhs =>
    rw [← Measure.ae_ennreal_smul_measure_eq hm' edge,← sum_edge hm,ae_finsetSum_measure_iff]
  simp only [mem_range]
  exact forall_congr' fun a => forall_congr' fun _ => (zoom_embedding hm a).ae_map_iff

theorem integrable_edge_iff (hm : 0 < m) {f : ℝ → ℝ} :
    Integrable f edge ↔ ∀ a < m, Integrable (fun t => f (zoom m a t)) edge := by
  have hm' : (m : ℝ≥0∞) ≠ 0 := by positivity
  rw [← integrable_smul_measure hm' (ENNReal.natCast_ne_top m),← sum_edge hm,
    integrable_finsetSum_measure]
  simp only [mem_range]
  exact forall_congr' fun a => forall_congr' fun _ =>
    (zoom_embedding hm a).integrable_map_iff

theorem integrable_cell_iff (hm : 0 < m) {f : ℝ × ℝ → ℝ} :
    Integrable f cell ↔ ∀ a < m, ∀ b < m, Integrable (fun z => f (patch m a b z)) cell := by
  have hm' : (m : ℝ≥0∞)^2 ≠ 0 := by positivity
  rw [← integrable_smul_measure hm' (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)),
    ← sum_cell hm]
  simp only [integrable_finsetSum_measure,mem_range]
  exact forall_congr' fun a => forall_congr' fun _ => forall_congr' fun b =>
    forall_congr' fun _ => (patch_embedding hm a b).integrable_map_iff

theorem integral_cell_sum (hm : 0 < m) {f : ℝ × ℝ → ℝ} (hf : Integrable f cell) :
    (∫ z, f z ∂cell) =
      ∑ b ∈ range m, ∑ a ∈ range m, ∫ z, f (patch m a b z) / (m:ℝ)^2 ∂cell := by
  have hm' : (m:ℝ)^2 ≠ 0 := by positivity
  have hi (a : ℕ) (ha : a ∈ range m) (b : ℕ) (hb : b ∈ range m) :
      Integrable f (cell.map (patch m a b)) :=
    (patch_embedding hm a b).integrable_map_iff.mpr <|
      (integrable_cell_iff hm).mp hf a (mem_range.mp ha) b (mem_range.mp hb)
  calc
    _ = (∫ z, f z ∂(m:ℝ≥0∞)^2 • cell) / (m:ℝ)^2 := by
      rw [integral_smul_measure,ENNReal.toReal_pow,ENNReal.toReal_natCast,smul_eq_mul,
        mul_div_cancel_left₀ _ hm']
    _ = _ := by
      rw [← sum_cell hm,integral_finsetSum_measure (fun a ha =>
        integrable_finsetSum_measure.mpr (hi a ha)),sum_div]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [integral_finsetSum_measure (hi a ha),sum_div]
      apply sum_congr rfl
      intro b _
      rw [(patch_embedding hm a b).integral_map,integral_div]

theorem ae_segment : ∀ᵐ t ∂edge, t ∈ Set.Ico (0:ℝ) 1 := by
  rw [edge,← Measure.restrict_congr_set Ico_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ico

theorem ae_patch : ∀ᵐ z ∂cell, z.1 ∈ Set.Ico (0:ℝ) 1 ∧ z.2 ∈ Set.Ico (0:ℝ) 1 := by
  exact (Measure.quasiMeasurePreserving_fst.ae ae_segment).and (Measure.quasiMeasurePreserving_snd.ae ae_segment)

theorem integral_zoom (hm : 0 < m) (a : ℕ) (x : ℝ) (d : ℝ → ℝ) :
    (∫ t in Set.Icc (zoom m a 0) (zoom m a x), d t) =
      ∫ t in Set.Icc 0 x, d (zoom m a t) / m := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [integral_div,← (zoom_embedding hm a).integral_map, map_segment hm,
    integral_smul_measure,ENNReal.toReal_natCast,smul_eq_mul,mul_div_cancel_left₀ _ hm']

end Diffraction.Continuum.Mesh
