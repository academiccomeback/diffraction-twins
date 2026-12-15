import Diffraction.Recovery.CellMove

/-!
# Testing a translated vertical derivative against an arbitrary L² field
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Stokes
open MeasureTheory Filter Topology

/-- Vertical regularity of one cell. -/
structure Regular (f d : PlaneFn) : Prop where
  value : SquareIntegrable f
  deriv : SquareIntegrable d
  lines : ∀ᵐ x ∂edge, Along (fun y => f (x,y)) (fun y => d (x,y))

variable {f d g e b : PlaneFn}

theorem integral_forward (s : ℝ) (f g b : PlaneFn) (x : ℝ) :
    (∫ y, b (x,y)*forward s f g (x,y) ∂edge) =
      ∫ y, b (x,y)*step s (stack (fun t => f (x,t)) (fun t => g (x,t))) y ∂edge := by
  apply integral_congr_ae
  filter_upwards [edge_ae] with y hy
  simp only [forward,step,up,stack,if_pos hy.2]

theorem weak_forward (hf : Regular f d) (hg : Regular g e) (hb : SquareIntegrable b)
    (matchEdge : ∀ᵐ x ∂edge, f (x,1) = g (x,0)) :
    Tendsto (fun n => ∫ z, b z * forward (spacing n) f g z ∂cell) atTop
      (𝓝 (∫ z, b z * d z ∂cell)) := by
  let M (x : ℝ) := (∫ y, b (x,y)^2 ∂edge) + ((∫ y, d (x,y)^2 ∂edge) + (∫ y, e (x,y)^2 ∂edge))
  have hM : Integrable M edge := hb.2.integral_prod_left.add
    (hf.deriv.2.integral_prod_left.add hg.deriv.2.integral_prod_left)
  have htest : ∀ᵐ x ∂edge,
      Tendsto (fun n => ∫ y, b (x,y)*forward (spacing n) f g (x,y) ∂edge) atTop
        (𝓝 (∫ y, b (x,y)*d (x,y) ∂edge)) ∧
      ∀ n, ‖∫ y, b (x,y)*forward (spacing n) f g (x,y) ∂edge‖ ≤ M x := by
    filter_upwards [hf.lines,hg.lines,matchEdge,hf.deriv.2.prod_right_ae,
      hg.deriv.2.prod_right_ae,hb.1.prod_right_ae,hb.2.prod_right_ae] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
    simp_rw [integral_forward]
    exact paired_step h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hi (n : ℕ) := hb.mul (forward_square hf.value hg.value (spacing_pos n) (spacing_le n))
  simp_rw [fun n => integral_prod _ (hi n), integral_prod _ (hb.mul hf.deriv)]
  exact tendsto_integral_of_dominated_convergence M (fun n => (hi n).integral_prod_left.1) hM
    (fun n => htest.mono fun _ h => h.2 n) (htest.mono fun _ h => h.1)

theorem reverse_line {u r : ℝ → ℝ} (hu : Along u r) :
    Along (fun y => u (1-y)) (fun y => -r (1-y)) := by
  refine ⟨(unit_reflect.integrable_comp_of_integrable hu.1).neg,fun t ht => ?_⟩
  have hm : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hn : 1-t ≤ 1 := sub_le_self _ ht.1
  have he : (∫ y, r (1-y) ∂seg 0 t) = ∫ y, r y ∂seg (1-t) 1 :=
    reflect_integral (by rfl) (sub_zero 1) r
  have hs : (∫ y, r y ∂edge) = (∫ y, r y ∂seg 0 (1-t)) + (∫ y, r y ∂seg (1-t) 1) := by
    rw [show edge = seg 0 (1-t) + seg (1-t) 1 from seg_split hm hn,
      integral_add_measure (hu.1.mono_measure (seg_mono le_rfl hn))
        (hu.1.mono_measure (seg_mono hm le_rfl))]
  change u (1-t) = u (1-0) + ∫ y, -r (1-y) ∂seg 0 t
  rw [sub_zero,integral_neg,he,hu.2 (1-t) ⟨hm,hn⟩,
    show u 1 = u 0 + ∫ y, r y ∂edge from hu.2 1 ⟨zero_le_one,le_rfl⟩,hs]
  rw [seg,seg]
  ring

theorem Regular.reverse (hf : Regular f d) :
    Regular (mirror f) (fun z => -mirror d z) := by
  have hd := mirror_square hf.deriv
  refine ⟨mirror_square hf.value, ⟨hd.1.neg, ?_⟩,hf.lines.mono fun x hx => reverse_line hx⟩
  simpa only [neg_sq] using hd.2

theorem mirror_integral (f : PlaneFn) : (∫ z, f (z.1,1-z.2) ∂cell) = ∫ z, f z ∂cell :=
  band_reflect_integral (sub_self 1) (sub_zero 1) f

theorem weak_backward (hf : Regular f d) (hg : Regular g e) (hb : SquareIntegrable b)
    (matchEdge : ∀ᵐ x ∂edge, f (x,0) = g (x,1)) :
    Tendsto (fun n => ∫ z, b z * backward (spacing n) f g z ∂cell) atTop
      (𝓝 (∫ z, b z * d z ∂cell)) := by
  have he : ∀ᵐ x ∂edge, mirror f (x,1) = mirror g (x,0) := by simpa [mirror] using matchEdge
  have ha := (weak_forward hf.reverse hg.reverse (mirror_square hb) he).neg
  have eq (s : ℝ) : (∫ z, b z * backward s f g z ∂cell) =
      -(∫ z, mirror b z * forward s (mirror f) (mirror g) z ∂cell) := by
    rw [← mirror_integral (fun z => b z * backward s f g z),← integral_neg]
    apply integral_congr_ae
    filter_upwards with z
    simp only [backward,down,mirror,forward,sub_sub_cancel]
    ring
  have eq' : (∫ z, b z * d z ∂cell) = -(∫ z, mirror b z * -mirror d z ∂cell) := by
    rw [← mirror_integral (fun z => b z*d z)]
    simp only [mirror,mul_neg,integral_neg,neg_neg]
  simp_rw [eq,eq']
  exact ha

end Diffraction.Continuum.Stokes

