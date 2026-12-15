import Diffraction.Recovery.StokesZero

/-!
# The determinant integral for two arbitrary Sobolev competitors

Subtract the affine fields x/w and y/h to reduce to the homogeneous
identity. The two linear terms are fixed by the prescribed traces.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Finset Stokes

variable {w h : ℕ} {u v : Potential}

theorem Transverse.column_integral (hv : Transverse w h v) (hh : 0 < h) {i : ℕ} (hi : i < w) :
    ∑ j ∈ range h, (∫ z, v.dy i j z ∂cell) = 1 := by
  have hd (j : ℕ) (hj : j ∈ range h) := (hv.square i hi j (mem_range.mp hj)).2.2.1
  calc
    _ = ∑ j ∈ range h, ∫ x, (∫ y, v.dy i j (x,y) ∂edge) ∂edge :=
      sum_congr rfl fun j hj => integral_prod _ (hd j hj)
    _ = ∫ x, ∑ j ∈ range h, (∫ y, v.dy i j (x,y) ∂edge) ∂edge :=
      (integral_finsetSum _ (f := fun j x => ∫ y, v.dy i j (x,y) ∂edge)
        (fun j hj => (hd j hj).integral_prod_left)).symm
    _ = ∫ _ : ℝ, (1:ℝ) ∂edge := by
      apply integral_congr_ae
      filter_upwards [hv.vertical i hi,hv.bottom i hi,hv.top i hi] with x hx hb ht
      have step (j : ℕ) (hj : j < h) :
          v.value i j (x,0) + (∫ y, v.dy i j (x,y) ∂edge) = v.value i j (x,1) :=
        ((hx.along _ hj).2 1 ⟨zero_le_one,le_rfl⟩).symm
      have upto (m : ℕ) (hm : m < h) :
          ∑ j ∈ range m, (∫ y, v.dy i j (x,y) ∂edge) = v.value i m (x,0) := by
        induction m with
        | zero => simp [hb]
        | succ m ih =>
          rw [sum_range_succ,ih (by omega),step m (by omega),hx.matchEdge _ hm]
      have hl : h-1 < h := by omega
      conv_lhs => rw [← Nat.sub_add_cancel hh,sum_range_succ]
      rw [upto _ hl,step _ hl,ht]
    _ = 1 := by simp

private theorem shift_product {f g : PlaneFn} (hf : SquareIntegrable f) (hg : SquareIntegrable g)
    (a b : ℝ) :
    (∫ z, (f z-a)*(g z-b) ∂cell) = (∫ z, f z*g z ∂cell) - b*(∫ z, f z ∂cell) -
      a*(∫ z, g z ∂cell) + a*b := by
  have he := ((hf.mul hg).sub (hf.1.const_mul b)).sub (hg.1.const_mul a)
  have he' := (hf.mul hg).sub (hf.1.const_mul b)
  simp only [Pi.sub_def] at he he'
  have eq (z) : (f z-a)*(g z-b) = f z*g z - b*f z - a*g z + a*b := by ring
  simp_rw [eq]
  rw [integral_add he (integrable_const _),integral_sub he' (hg.1.const_mul a),
    integral_sub (hf.mul hg) (hf.1.const_mul b),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul]

private theorem shifted_sum (hw : 0 < w) (hh : 0 < h)
    (hu : Admissible w h u) (hv : Transverse w h v) :
    mixed w h (difference u (affinePlane (1/w) 0)).dx
      (difference v (affinePlane 0 (1/h))).dy = mixed w h u.dx v.dy - 1 := by
  let a := 1/(w:ℝ)
  let b := 1/(h:ℝ)
  have hx : ∑ j ∈ range h, ∑ i ∈ range w, (∫ z, u.dx i j z ∂cell) = (h:ℝ) := by
    rw [sum_congr rfl (fun j hj => hu.row_integral hw (mem_range.mp hj))]
    simp
  have hy : ∑ j ∈ range h, ∑ i ∈ range w, (∫ z, v.dy i j z ∂cell) = (w:ℝ) := by
    rw [sum_comm,sum_congr rfl (fun i hi => hv.column_integral hh (mem_range.mp hi))]
    simp
  calc
    _ = ∑ j ∈ range h, ∑ i ∈ range w,
        ((∫ z, u.dx i j z * v.dy i j z ∂cell) - b*(∫ z, u.dx i j z ∂cell) -
          a*(∫ z, v.dy i j z ∂cell) + a*b) := by
      refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
      exact shift_product (hu.square i (mem_range.mp hi) j (mem_range.mp hj)).2.1
        (hv.square i (mem_range.mp hi) j (mem_range.mp hj)).2.2 a b
    _ = _ := by
      simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,hx,hy,
        sum_const,card_range,nsmul_eq_mul,mixed,rowPair,row]
      unfold a b
      field_simp
      ring

/-- The determinant pairing is one for the full linewise Sobolev classes
with prescribed left/right and bottom/top traces, respectively. -/
theorem sobolev_determinant (hw : 0 < w) (hh : 0 < h)
    (hu : Admissible w h u) (hv : Transverse w h v) :
    ∑ j ∈ range h, ∑ i ∈ range w,
      (∫ z, (u.dx i j z * v.dy i j z - u.dy i j z * v.dx i j z) ∂cell) = 1 := by
  have e := Stokes.homogeneous hw hh
    (hu.linewise.sub (affineLinewise w h (1/w) 0)) (subtract_x hw hu)
    (hv.toLinewise.sub (affineLinewise w h 0 (1/h))) (subtract_y hh hv)
  rw [shifted_sum hw hh hu hv] at e
  have h₁ : (difference v (affinePlane 0 (1/h))).dx = v.dx := by
    funext i j z
    simp [difference,affinePlane]
  have h₂ : (difference u (affinePlane (1/w) 0)).dy = u.dy := by
    funext i j z
    simp [difference,affinePlane]
  rw [h₁,h₂] at e
  calc
    _ = mixed w h u.dx v.dy - mixed w h v.dx u.dy := by
      simp only [mixed,rowPair,row,← sum_sub_distrib]
      refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
      obtain ⟨_,xu,yu⟩ := hu.square i (mem_range.mp hi) j (mem_range.mp hj)
      obtain ⟨_,xv,yv⟩ := hv.square i (mem_range.mp hi) j (mem_range.mp hj)
      rw [integral_sub (xu.mul yv) (yu.mul xv)]
      simp only [mul_comm]
    _ = 1 := by linarith only [e]

end Diffraction.Continuum

