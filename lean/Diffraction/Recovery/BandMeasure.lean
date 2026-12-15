import Diffraction.Recovery.LineParts

/-!
# Translation and reflection of horizontal bands
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Stokes
open MeasureTheory Filter

abbrev seg (a b : ℝ) : Measure ℝ := volume.restrict (Set.Icc a b)
abbrev band (a b : ℝ) : Measure (ℝ × ℝ) := edge.prod (seg a b)

variable {a b c d s : ℝ}

theorem seg_split (hab : a ≤ b) (hbc : b ≤ c) : seg a c = seg a b + seg b c := by
  unfold seg
  simp_rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [← Measure.restrict_union (by
      rw [Set.disjoint_left]
      exact fun _ hx hy => not_lt_of_ge hx.2 hy.1)
    measurableSet_Ioc, Set.Ioc_union_Ioc_eq_Ioc hab hbc]

theorem band_split (hab : a ≤ b) (hbc : b ≤ c) : band a c = band a b + band b c := by
  unfold band
  rw [seg_split hab hbc,Measure.prod_add]

theorem seg_mono (hab : a ≤ b) (hcd : c ≤ d) : seg b c ≤ seg a d :=
  Measure.restrict_mono_set _ (Set.Icc_subset_Icc hab hcd)

theorem band_mono (hab : a ≤ b) (hcd : c ≤ d) : band b c ≤ band a d := by
  rw [band,band,edge,seg,seg,Measure.prod_restrict,Measure.prod_restrict]
  exact Measure.restrict_mono_set _ (Set.prod_mono (Set.Subset.rfl) (Set.Icc_subset_Icc hab hcd))

theorem seg_ae (a b : ℝ) : ∀ᵐ t ∂seg a b, t ∈ Set.Icc a b := ae_restrict_mem measurableSet_Icc

theorem band_ae (a b : ℝ) : ∀ᵐ z ∂band a b, z.2 ∈ Set.Icc a b := by
  rw [band,edge,seg,Measure.prod_restrict]
  exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun _ h => h.2

theorem seg_move (ha : a+s = c) (hb : b+s = d) :
    MeasurePreserving (fun t : ℝ => t+s) (seg a b) (seg c d) := by
  have he : (fun t : ℝ => t+s) ⁻¹' Set.Icc c d = Set.Icc a b := by
    ext t
    simp only [Set.mem_preimage,Set.mem_Icc,← ha,← hb,add_le_add_iff_right]
  simpa only [he] using (measurePreserving_add_right (volume : Measure ℝ) s).restrict_preimage
    (measurableSet_Icc (a := c) (b := d))

theorem reverse_measure (s : ℝ) :
    MeasurePreserving (fun t : ℝ => s-t) volume volume := by
  have hm : Measurable (fun t : ℝ => s-t) := by fun_prop
  refine ⟨hm, Eq.symm ?_⟩
  apply Measure.ext_of_Icc
  intro a b _
  have he : (fun t : ℝ => s-t) ⁻¹' Set.Icc a b = Set.Icc (s-b) (s-a) := by
    ext t
    simp only [Set.mem_preimage,Set.mem_Icc]
    constructor
    · rintro ⟨h₁,h₂⟩
      constructor <;> linarith
    · rintro ⟨h₁,h₂⟩
      constructor <;> linarith
  rw [Measure.map_apply hm measurableSet_Icc,he,Real.volume_Icc,Real.volume_Icc]
  congr 1
  ring

theorem seg_reflect (ha : s-b = c) (hb : s-a = d) :
    MeasurePreserving (fun t : ℝ => s-t) (seg a b) (seg c d) := by
  have he : (fun t : ℝ => s-t) ⁻¹' Set.Icc c d = Set.Icc a b := by
    ext t
    simp only [Set.mem_preimage,Set.mem_Icc,← ha,← hb,sub_le_sub_iff_left]
    exact and_comm
  simpa only [he] using (reverse_measure s).restrict_preimage
    (measurableSet_Icc (a := c) (b := d))

theorem band_move (ha : a+s = c) (hb : b+s = d) :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1,z.2+s)) (band a b) (band c d) :=
  (MeasurePreserving.id edge).prod (seg_move ha hb)

theorem band_reflect (ha : s-b = c) (hb : s-a = d) :
    MeasurePreserving (fun z : ℝ × ℝ => (z.1,s-z.2)) (band a b) (band c d) :=
  (MeasurePreserving.id edge).prod (seg_reflect ha hb)

theorem move_integral (ha : a+s = c) (hb : b+s = d) (F : ℝ → ℝ) :
    (∫ t, F (t+s) ∂seg a b) = ∫ t, F t ∂seg c d :=
  (seg_move ha hb).integral_comp (MeasurableEquiv.addRight s).measurableEmbedding F

theorem reflect_integral (ha : s-b = c) (hb : s-a = d) (F : ℝ → ℝ) :
    (∫ t, F (s-t) ∂seg a b) = ∫ t, F t ∂seg c d :=
  (seg_reflect ha hb).integral_comp (MeasurableEquiv.subLeft s).measurableEmbedding F

theorem band_move_integral (ha : a+s = c) (hb : b+s = d) (F : ℝ × ℝ → ℝ) :
    (∫ z, F (z.1,z.2+s) ∂band a b) = ∫ z, F z ∂band c d :=
  (band_move ha hb).integral_comp
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight s)).measurableEmbedding F

theorem band_reflect_integral (ha : s-b = c) (hb : s-a = d) (F : ℝ × ℝ → ℝ) :
    (∫ z, F (z.1,s-z.2) ∂band a b) = ∫ z, F z ∂band c d :=
  (band_reflect ha hb).integral_comp
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subLeft s)).measurableEmbedding F

theorem unit_reflect : MeasurePreserving (fun t : ℝ => 1-t) edge edge :=
  seg_reflect (sub_self 1) (sub_zero 1)

theorem cell_reflect : MeasurePreserving (fun z : ℝ × ℝ => (z.1,1-z.2)) cell cell :=
  band_reflect (sub_self 1) (sub_zero 1)

end Diffraction.Continuum.Stokes

