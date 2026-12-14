import Diffraction.Recovery.FEMSquare

/-!
# The boundary identity for the reciprocal trial

For almost every t, integrate the first part of the determinant along
the horizontal segment at height t, and the second part along the
vertical segment at abscissa t. Both segments meet the diagonal at
(t,t). Their two diagonal terms have opposite signs. Interior boundary
terms then cancel between adjacent squares, before integrating over t.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Finset

variable {w h i j : ℕ} {p : Nodes} {u : Potential} {t : ℝ}

def detDensity (u : Potential) (p : Nodes) (i j : ℕ) (z : ℝ × ℝ) :=
  u.dx i j z * (triangle p).dy i j z - u.dy i j z * (triangle p).dx i j z

def slicePair (u : Potential) (p : Nodes) (i j : ℕ) (t : ℝ) :=
  (∫ x, u.dx i j (x,t) * (triangle p).dy i j (x,t) ∂edge) -
  (∫ y, u.dy i j (t,y) * (triangle p).dx i j (t,y) ∂edge)

theorem slice_pair_formula (p : Nodes) (hi : i < w) (hj : j < h)
    (hx : Horizontal w u j t) (hy : Vertical h u i t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    slicePair u p i j t =
      (u.value i j (1,t) * stepY p (i+1) j - u.value i j (0,t) * stepY p i j) -
      (u.value i j (t,1) * stepX p i (j+1) - u.value i j (t,0) * stepX p i j) := by
  have h₁ := (hx.along i hi).flux (stepY p i j) (stepY p (i+1) j) ht
  have h₂ := (hy.along j hj).flux (stepX p i j) (stepX p i (j+1)) ht
  simp only [slicePair,triangle]
  rw [h₁,h₂]
  unfold stepX stepY
  ring

theorem det_fubini (p : Nodes) (hu : Admissible w h u) (hi : i < w) (hj : j < h) :
    Integrable (detDensity u p i j) cell ∧ Integrable (slicePair u p i j) edge ∧
    (∫ z, detDensity u p i j z ∂cell) = ∫ t, slicePair u p i j t ∂edge := by
  obtain ⟨_,hx,hy⟩ := hu.square i hi j hj
  have ha : Integrable (fun z => u.dx i j z * (triangle p).dy i j z) cell :=
    ramp_mul_integrable hx.1 measurable_snd measurable_fst _ _
  have hb : Integrable (fun z => u.dy i j z * (triangle p).dx i j z) cell :=
    ramp_mul_integrable hy.1 measurable_fst measurable_snd _ _
  refine ⟨ha.sub hb,ha.integral_prod_right.sub hb.integral_prod_left,?_⟩
  unfold detDensity slicePair
  rw [integral_sub ha hb,integral_prod_symm _ ha,integral_prod _ hb,
    integral_sub ha.integral_prod_right hb.integral_prod_left]

private theorem matching_edges {n : ℕ} (hn : 0 < n) (a b : ℕ → ℝ)
    (hmatch : ∀ i, i+1 < n → a i = b (i+1)) :
    ∑ i ∈ range n, (a i - b i) = a (n-1) - b 0 := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih (by omega) (fun i hi => hmatch i (by omega)),
        Nat.add_sub_cancel,Nat.add_sub_cancel,hmatch n (by omega)]
      ring

theorem slice_total (hw : 0 < w) (hh : 0 < h) (hp : BottomTop w h p)
    (hx : ∀ j ∈ range h, Horizontal w u j t)
    (hy : ∀ i ∈ range w, Vertical h u i t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∑ j ∈ range h, ∑ i ∈ range w, slicePair u p i j t = 1 := by
  let X := fun i j =>
    u.value i j (1,t) * stepY p (i+1) j - u.value i j (0,t) * stepY p i j
  let Y := fun i j =>
    u.value i j (t,1) * stepX p i (j+1) - u.value i j (t,0) * stepX p i j
  have hX (j : ℕ) (hj : j ∈ range h) :
      ∑ i ∈ range w, X i j = stepY p w j := by
    have hline := hx j hj
    unfold X
    rw [matching_edges hw (fun i => u.value i j (1,t) * stepY p (i+1) j)
      (fun i => u.value i j (0,t) * stepY p i j)
      (fun i hi => by rw [hline.matchEdge i hi])]
    rw [hline.left,hline.right,Nat.sub_add_cancel hw,one_mul,zero_mul,sub_zero]
  have hY (i : ℕ) (hi : i ∈ range w) :
      ∑ j ∈ range h, Y i j = 0 := by
    have hline := hy i hi
    have hi' := mem_range.mp hi
    unfold Y
    rw [matching_edges hh (fun j => u.value i j (t,1) * stepX p i (j+1))
      (fun j => u.value i j (t,0) * stepX p i j)
      (fun j hj => by rw [hline.matchEdge j hj])]
    simp [stepX,Nat.sub_add_cancel hh,(hp i hi'.le).1,(hp i hi'.le).2,
      (hp (i+1) hi').1,(hp (i+1) hi').2]
  calc
    _ = ∑ j ∈ range h, ∑ i ∈ range w, (X i j - Y i j) := by
      refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
      exact slice_pair_formula p (mem_range.mp hi) (mem_range.mp hj) (hx j hj) (hy i hi) ht
    _ = (∑ j ∈ range h, stepY p w j) - ∑ i ∈ range w, (0:ℝ) := by
      simp only [sum_sub_distrib]
      rw [sum_congr rfl hX, sum_comm (s := range h) (t := range w),
        sum_congr rfl hY]
    _ = 1 := by
      unfold stepY
      rw [sum_range_sub (p w), (hp w le_rfl).1,(hp w le_rfl).2,sum_const_zero,sub_zero,sub_zero]

/-- Unit determinant pairing for every admissible Sobolev potential and
every complementary piecewise affine trial. -/
theorem determinant_one (hw : 0 < w) (hh : 0 < h) (hp : BottomTop w h p)
    (hu : Admissible w h u) :
    ∑ j ∈ range h, ∑ i ∈ range w, (∫ z, detDensity u p i j z ∂cell) = 1 := by
  have hint (j : ℕ) (hj : j ∈ range h) (i : ℕ) (hi : i ∈ range w) :
      Integrable (slicePair u p i j) edge :=
    (det_fubini p hu (mem_range.mp hi) (mem_range.mp hj)).2.1
  have hline : ∀ᵐ t ∂edge, ∀ j ∈ range h, Horizontal w u j t :=
    (Filter.eventually_all_finset _).mpr fun j hj => hu.horizontal j (mem_range.mp hj)
  have vline : ∀ᵐ t ∂edge, ∀ i ∈ range w, Vertical h u i t :=
    (Filter.eventually_all_finset _).mpr fun i hi => hu.vertical i (mem_range.mp hi)
  calc
    _ = ∑ j ∈ range h, ∫ t, (∑ i ∈ range w, slicePair u p i j t) ∂edge := by
      refine sum_congr rfl fun j hj => ?_
      rw [integral_finsetSum _ (hint j hj)]
      exact sum_congr rfl fun i hi => (det_fubini p hu (mem_range.mp hi) (mem_range.mp hj)).2.2
    _ = ∫ t, ∑ j ∈ range h, ∑ i ∈ range w, slicePair u p i j t ∂edge := by
      symm
      apply integral_finsetSum
      intro j hj
      exact integrable_finsetSum _ (hint j hj)
    _ = ∫ _ : ℝ, (1:ℝ) ∂edge := by
      apply integral_congr_ae
      filter_upwards [hline,vline,edge_ae] with t hx hy ht
      exact slice_total hw hh hp hx hy ht
    _ = 1 := by simp

end Diffraction.Continuum
