import Diffraction.Recovery.MeshLine

/-!
# Refinement of the full admissible class

Restriction and gluing preserve square integrability, the matching
conditions on all interfaces and the vertical electrode values.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Mesh
open MeasureTheory Finset

variable {m a b i j w h : ℕ} {u : Potential} {f g : ℝ × ℝ → ℝ}

theorem square_congr (hf : SquareIntegrable f) (he : f =ᵐ[cell] g) : SquareIntegrable g :=
  ⟨hf.1.congr he, hf.2.congr (he.mono fun _ h => congrArg (fun x : ℝ => x^2) h)⟩

theorem square_div (hf : SquareIntegrable f) (c : ℝ) :
    SquareIntegrable (fun z => f z / c) := by
  exact ⟨hf.1.div_const c,by simp only [div_pow]; exact hf.2.div_const _⟩

theorem square_mul (hf : SquareIntegrable f) (c : ℝ) :
    SquareIntegrable (fun z => c * f z) := by
  exact ⟨hf.1.const_mul c,by simp only [mul_pow]; exact hf.2.const_mul _⟩

theorem square_iff (hm : 0 < m) :
    SquareIntegrable f ↔ ∀ a < m, ∀ b < m, SquareIntegrable (fun z => f (patch m a b z)) := by
  unfold SquareIntegrable
  rw [integrable_cell_iff hm,integrable_cell_iff hm]
  constructor
  · exact fun h a ha b hb => ⟨h.1 a ha b hb,h.2 a ha b hb⟩
  exact fun h => ⟨fun a ha b hb => (h a ha b hb).1,fun a ha b hb => (h a ha b hb).2⟩

theorem cut_admissible (hm : 0 < m) (hw : 0 < w) (hu : Admissible w h u) :
    Admissible (w*m) (h*m) (cut m u) := by
  constructor
  · intro i hi j hj
    obtain ⟨hv,hx,hy⟩ := hu.square (i/m) ((Nat.div_lt_iff_lt_mul hm).mpr hi)
      (j/m) ((Nat.div_lt_iff_lt_mul hm).mpr hj)
    have hq {f : ℝ × ℝ → ℝ} (hf : SquareIntegrable f) :=
      (square_iff hm).mp hf _ (Nat.mod_lt i hm) _ (Nat.mod_lt j hm)
    exact ⟨hq hv,square_div (hq hx) m,square_div (hq hy) m⟩
  · intro j hj
    have hl := hu.horizontal _ ((Nat.div_lt_iff_lt_mul hm).mpr hj)
    filter_upwards [(ae_edge_iff hm).mp hl _ (Nat.mod_lt j hm)] with t ht
    exact cut_horizontal hm hw ht
  · intro i hi
    have hl := hu.vertical _ ((Nat.div_lt_iff_lt_mul hm).mpr hi)
    filter_upwards [(ae_edge_iff hm).mp hl _ (Nat.mod_lt i hm)] with t ht
    exact cut_vertical hm ht

/-- Away from subcell walls the chart change and its inverse cancel. -/
theorem join_patch (u : Potential) (i j : ℕ) (ha : a < m) (hb : b < m) :
    (fun z => (join m u).value i j (patch m a b z)) =ᵐ[cell] u.value (i*m+a) (j*m+b) ∧
    (fun z => (join m u).dx i j (patch m a b z)) =ᵐ[cell]
      (fun z => m*u.dx (i*m+a) (j*m+b) z) ∧
    (fun z => (join m u).dy i j (patch m a b z)) =ᵐ[cell]
      (fun z => m*u.dy (i*m+a) (j*m+b) z) := by
  refine ⟨?_,?_,?_⟩ <;>
    filter_upwards [ae_patch] with z hz <;>
    simp only [join, patch, Prod.map_fst, Prod.map_snd, idx_zoom ha hz.1,
      idx_zoom hb hz.2, loc_zoom ha hz.1,loc_zoom hb hz.2,Prod.mk.eta]

theorem join_admissible (hm : 0 < m) (hw : 0 < w) (hu : Admissible (w*m) (h*m) u) :
    Admissible w h (join m u) := by
  constructor
  · intro i hi j hj
    refine ⟨(square_iff hm).mpr ?_,(square_iff hm).mpr ?_,(square_iff hm).mpr ?_⟩ <;>
      intro a ha b hb <;>
      obtain ⟨hv,hx,hy⟩ := hu.square _ (block_lt hi ha) _ (block_lt hj hb) <;>
      obtain ⟨ev,ex,ey⟩ := join_patch u i j ha hb
    · exact square_congr hv ev.symm
    · exact square_congr (square_mul hx m) ex.symm
    · exact square_congr (square_mul hy m) ey.symm
  · intro j hj
    apply (ae_edge_iff hm).mpr
    intro b hb
    filter_upwards [hu.horizontal _ (block_lt hj hb),ae_segment] with t ht ht'
    apply join_horizontal hm hw
    rw [idx_zoom hb ht',loc_zoom hb ht']
    exact ht
  · intro i hi
    apply (ae_edge_iff hm).mpr
    intro a ha
    filter_upwards [hu.vertical _ (block_lt hi ha),ae_segment] with t ht ht'
    apply join_vertical hm
    rw [idx_zoom ha ht',loc_zoom ha ht']
    exact ht

end Diffraction.Continuum.Mesh
