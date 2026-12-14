import Diffraction.Recovery.MeshMeasure

/-!
# Cutting and gluing a Sobolev slice

The glued value at a common endpoint is taken from the next segment.
The matching condition makes this agree with both traces. The derivative
may jump there, which is harmless in the integral representation.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Mesh
open MeasureTheory Finset

def idx (m : ℕ) (t : ℝ) := min (m-1) ⌊(m:ℝ)*t⌋₊
def loc (m : ℕ) (t : ℝ) := (m:ℝ)*t-idx m t

def glue (m : ℕ) (F : ℕ → ℝ → ℝ) (t : ℝ) := F (idx m t) (loc m t)

variable {m a : ℕ} {x y : ℝ} {f d : ℝ → ℝ} {F D : ℕ → ℝ → ℝ}

theorem idx_zero (m : ℕ) : idx m 0 = 0 := by simp [idx]
theorem loc_zero (m : ℕ) : loc m 0 = 0 := by simp [loc,idx_zero]
theorem idx_one (m : ℕ) : idx m 1 = m-1 := by simp [idx]
theorem loc_one (hm : 0 < m) : loc m 1 = 1 := by simp [loc,idx_one,Nat.cast_sub hm]

theorem idx_lt (hm : 0 < m) (t : ℝ) : idx m t < m := by
  unfold idx
  omega

theorem loc_mem (hm : 0 < m) (hx : x ∈ Set.Icc (0:ℝ) 1) : loc m x ∈ Set.Icc (0:ℝ) 1 := by
  rcases hx.2.eq_or_lt with rfl | h
  · simp [loc_one hm]
  have hx0 := hx.1
  have hmx : 0 ≤ (m:ℝ) * x := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  have hy : ⌊(m:ℝ)*x⌋₊ < m := (Nat.floor_lt hmx).mpr (by nlinarith)
  rw [loc,idx,min_eq_right (by omega),Set.mem_Icc]
  exact ⟨sub_nonneg.mpr (Nat.floor_le hmx),by linarith [Nat.lt_floor_add_one ((m:ℝ)*x)]⟩

theorem zoom_loc (hm : 0 < m) (t : ℝ) : zoom m (idx m t) (loc m t) = t := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  unfold zoom loc
  field_simp
  ring

theorem idx_zoom (ha : a < m) (hx : x ∈ Set.Ico (0:ℝ) 1) : idx m (zoom m a x) = a := by
  have hm : 0 < m := by omega
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have hx0 := hx.1
  have he : ⌊(a:ℝ)+x⌋₊ = a :=
    (Nat.floor_eq_iff (by positivity : 0 ≤ (a:ℝ)+x)).mpr
      ⟨le_add_of_nonneg_right hx0,add_lt_add_right hx.2 _⟩
  rw [idx,zoom,mul_div_cancel₀ _ hm',he,min_eq_right (by omega)]

theorem loc_zoom (ha : a < m) (hx : x ∈ Set.Ico (0:ℝ) 1) : loc m (zoom m a x) = x := by
  have hm : 0 < m := by omega
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [loc,idx_zoom ha hx,zoom,mul_div_cancel₀ _ hm',add_sub_cancel_left]

theorem glue_zoom (ha : a < m) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hF : ∀ k, k+1 < m → F k 1 = F (k+1) 0) :
    glue m F (zoom m a x) = F a x := by
  rcases hx.2.eq_or_lt with rfl | h
  · by_cases h : a+1 < m
    · have hz : (0:ℝ) ∈ Set.Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
      rw [zoom_adjacent,hF a h,glue,idx_zoom h hz,loc_zoom h hz]
    have hm : 0 < m := by omega
    rw [show a = m-1 by omega,zoom_end hm,glue,idx_one,loc_one hm]
  have h' : x ∈ Set.Ico (0:ℝ) 1 := ⟨hx.1,h⟩
  rw [glue,idx_zoom ha h',loc_zoom ha h']

theorem split_integral (hd : Integrable d edge) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    (∫ t in Set.Icc 0 y, d t) = (∫ t in Set.Icc 0 x, d t) + (∫ t in Set.Icc x y, d t) := by
  have h : IntegrableOn d (Set.Icc 0 1) := hd
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← Set.Ioc_union_Ioc_eq_Ioc hx hxy]
  exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (h.mono_set fun _ z => ⟨z.1.le,z.2.trans (hxy.trans hy)⟩)
    (h.mono_set fun _ z => ⟨hx.trans z.1.le,z.2.trans hy⟩)

theorem cut_along (hf : Along f d) (ha : a < m) :
    Along (fun t => f (zoom m a t)) (fun t => d (zoom m a t)/m) := by
  have hm : 0 < m := by omega
  refine ⟨((integrable_edge_iff hm).mp hf.1 a ha).div_const _,fun t ht => ?_⟩
  have hz := zoom_mem ha (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  have ht' := zoom_mem ha ht
  dsimp only
  rw [hf.2 _ ht',hf.2 _ hz,split_integral hf.1 hz.1 ((zoom_mono hm a).monotone ht.1)
    ht'.2,integral_zoom hm,add_assoc]


theorem glue_along (hm : 0 < m) (hf : ∀ a < m, Along (F a) (D a))
    (hF : ∀ k, k+1 < m → F k 1 = F (k+1) 0) :
    Along (glue m F) (fun t => m * glue m D t) := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  let d : ℝ → ℝ := fun t => m * glue m D t
  have patch_d (a : ℕ) (ha : a < m) :
      (fun t => d (zoom m a t)) =ᵐ[edge] (fun t => m * D a t) := by
    filter_upwards [ae_segment] with t ht
    simp only [d,glue,idx_zoom ha ht,loc_zoom ha ht]
  have hd : Integrable d edge := by
    apply (integrable_edge_iff hm).mpr
    exact fun a ha => ((hf a ha).1.const_mul m).congr (patch_d a ha).symm
  have step (a : ℕ) (ha : a < m) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      glue m F (zoom m a x) =
        glue m F (zoom m a 0) + ∫ t in Set.Icc (zoom m a 0) (zoom m a x), d t := by
    have hz : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    rw [glue_zoom ha hx hF,glue_zoom ha hz hF,(hf a ha).2 x hx,integral_zoom hm]
    congr 1
    apply integral_congr_ae
    have hmz : volume.restrict (Set.Icc 0 x) ≤ edge :=
      Measure.restrict_mono_set _ (Set.Icc_subset_Icc_right hx.2)
    filter_upwards [(patch_d a ha).filter_mono (ae_mono hmz)] with t ht

    rw [ht,mul_div_cancel_left₀ _ hm']
  have extend (a : ℕ) (ha : a < m) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
      (hbase : glue m F (zoom m a 0) =
        glue m F 0 + ∫ t in Set.Icc 0 (zoom m a 0), d t) :
      glue m F (zoom m a x) = glue m F 0 + ∫ t in Set.Icc 0 (zoom m a x), d t := by
    have hz := zoom_mem ha (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
    rw [step a ha x hx,hbase,split_integral hd hz.1 ((zoom_mono hm a).monotone hx.1)
      (zoom_mem ha hx).2,add_assoc]
  have base (a : ℕ) (ha : a < m) : glue m F (zoom m a 0) =
        glue m F 0 + ∫ t in Set.Icc 0 (zoom m a 0), d t := by
    induction a with
    | zero => simp [zoom_zero]
    | succ a ih =>
      rw [← zoom_adjacent]
      exact extend a (by omega) 1 ⟨zero_le_one,le_rfl⟩ (ih (by omega))
  refine ⟨hd,fun x hx => ?_⟩
  simpa only [zoom_loc hm] using extend (idx m x) (idx_lt hm x) (loc m x) (loc_mem hm hx)
    (base _ (idx_lt hm x))

end Diffraction.Continuum.Mesh
