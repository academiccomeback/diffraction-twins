import Diffraction.Recovery.MeshClass
import Diffraction.Recovery.GridProof

/-!
# Conductance is unchanged by a uniform subdivision

For the two-dimensional Dirichlet integral, the area factor cancels the
square of the derivative factor. Consequently the certificate bounds on
the subdivided mesh apply directly to the continuum problem on the
original material squares.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Finset

namespace Mesh

variable {m i j w h : ℕ} {u : Potential}

theorem blocks (f : ℕ → ℝ) (n m : ℕ) :
    ∑ k ∈ range (n*m), f k = ∑ i ∈ range n, ∑ a ∈ range m, f (i*m+a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

theorem cut_cellEnergy (hm : 0 < m) (hu : Admissible w h u) (hi : i < w) (hj : j < h) :
    cellEnergy u i j = ∑ b ∈ range m, ∑ a ∈ range m,
      cellEnergy (cut m u) (i*m+a) (j*m+b) := by
  obtain ⟨_,hx,hy⟩ := hu.square i hi j hj
  unfold cellEnergy
  rw [integral_cell_sum hm (f := fun z => u.dx i j z ^ 2 + u.dy i j z ^ 2) (hx.2.add hy.2)]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro a ha
  simp only [cut, block_div i (mem_range.mp ha),block_div j (mem_range.mp hb),
    block_mod i (mem_range.mp ha),block_mod j (mem_range.mp hb),add_div,div_pow]

theorem cut_energy (hm : 0 < m) (hu : Admissible w h u) (σ : Conductivity) :
    energy (w*m) (h*m) (Check.refined m σ) (cut m u) = energy w h σ u := by
  unfold energy
  rw [blocks]
  apply sum_congr rfl
  intro j hj
  simp_rw [blocks _ w m]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [cut_cellEnergy hm hu (mem_range.mp hi) (mem_range.mp hj),mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [Check.refined,block_div i (mem_range.mp ha),block_div j (mem_range.mp hb)]

theorem cut_join_cellEnergy (hm : 0 < m) (u : Potential) (i j : ℕ) :
    cellEnergy (cut m (join m u)) i j = cellEnergy u i j := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  obtain ⟨_,hx,hy⟩ := join_patch u (i/m) (j/m) (Nat.mod_lt i hm) (Nat.mod_lt j hm)
  rw [Nat.div_add_mod', Nat.div_add_mod'] at hx hy
  apply integral_congr_ae
  filter_upwards [hx,hy] with z hz hz'
  simp only [cut,hz,hz',mul_div_cancel_left₀ _ hm']

theorem join_energy (hm : 0 < m) (hw : 0 < w) (hu : Admissible (w*m) (h*m) u)
    (σ : Conductivity) :
    energy w h σ (join m u) = energy (w*m) (h*m) (Check.refined m σ) u := by
  rw [← cut_energy hm (join_admissible hm hw hu)]
  simp only [energy,cut_join_cellEnergy hm]

end Mesh

namespace Check
open Mesh
variable {w h m a b den pA dA pB dB : ℕ} {σ : Conductivity}

theorem refine_conductance (hw : 0 < w) (hm : 0 < m) (hσ : ∀ i j, 0 ≤ σ i j) :
    conductance (w*m) (h*m) (refined m σ) = conductance w h σ := by
  apply le_antisymm
  · apply le_conductance hw
    intro u hu
    rw [← cut_energy hm hu σ]
    exact conductance_le (fun i j => hσ (i/m) (j/m)) (cut_admissible hm hw hu)
  · apply le_conductance (Nat.mul_pos hw hm)
    intro u hu
    rw [← join_energy hm hw hu σ]
    exact conductance_le hσ (join_admissible hm hw hu)

def ratio (w h a b den : ℕ) : ℝ :=
  conductance w h (medium w a den) / conductance w h (medium w b den)

/-- The four fields may use any uniform subdivision. The resulting bounds
concern the unrefined continuum conductances of the two input masks. -/
theorem original_enclosure (hw : 0 < w) (hh : 0 < h) (hm : 0 < m) (hd : 0 < den)
    (ha : Certified ⟨w,h,m,a,den,false⟩ pA)
    (ha' : Certified ⟨w,h,m,a,den,true⟩ dA)
    (hb : Certified ⟨w,h,m,b,den,false⟩ pB)
    (hb' : Certified ⟨w,h,m,b,den,true⟩ dB) :
    1 / (dualValue dA * primalValue den pB) ≤ ratio w h a b den ∧
    ratio w h a b den ≤ primalValue den pA * dualValue dB := by
  have he := checked_enclosure hw hh hm hd ha ha' hb hb'
  dsimp only at he
  rw [refine_conductance hw hm (fun i j => (medium_pos hd w a i j).le),
    refine_conductance hw hm (fun i j => (medium_pos hd w b i j).le)] at he
  exact he

end Check
end Diffraction.Continuum
