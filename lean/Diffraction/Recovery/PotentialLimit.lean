import Diffraction.Recovery.LineLimit

/-!
# Closure of the admissible class along rapidly converging sequences
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Filter Topology Finset

def potentialLimit (U : ℕ → Potential) : Potential where
  value i j := limitValue fun n => (U n).value i j
  dx i j := limitValue fun n => (U n).dx i j
  dy i j := limitValue fun n => (U n).dy i j

structure Approach (w h : ℕ) (U : ℕ → Potential) : Prop where
  admissible : ∀ n, Admissible w h (U n)
  values : ∀ i < w, ∀ j < h, Rapid (fun n => (U n).value i j)
  horiz : ∀ i < w, ∀ j < h, Rapid (fun n => (U n).dx i j)
  vert : ∀ i < w, ∀ j < h, Rapid (fun n => (U n).dy i j)

variable {w h : ℕ} {U : ℕ → Potential}

theorem Approach.limit_admissible (hu : Approach w h U) : Admissible w h (potentialLimit U) := by
  constructor
  · exact fun i hi j hj => ⟨(hu.values i hi j hj).limit_square, (hu.horiz i hi j hj).limit_square,
      (hu.vert i hi j hj).limit_square⟩
  · intro j hj
    have hrow : ∀ᵐ b ∂edge, ∀ n, Horizontal w (U n) j b :=
      ae_all_iff.mpr fun n => (hu.admissible n).horizontal j hj
    have hseg : ∀ᵐ b ∂edge, ∀ i < w, Along (fun a => (potentialLimit U).value i j (a,b))
        (fun a => (potentialLimit U).dx i j (a,b)) := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
      filter_upwards [horizontal_limit (hu.values i hi j hj) (hu.horiz i hi j hj)
        (hrow.mono fun _ h => fun n => (h n).along i hi)] with b hb
      exact hb.along
    filter_upwards [hrow,hseg] with b hb hb'
    refine ⟨hb',?_,?_,?_⟩
    · intro i hi
      exact congrArg (limUnder atTop) (funext fun n => (hb n).matchEdge i hi)
    · exact (congrArg (limUnder atTop) (funext fun n => (hb n).left)).trans
        (tendsto_const_nhds.limUnder_eq)
    · exact (congrArg (limUnder atTop) (funext fun n => (hb n).right)).trans
        (tendsto_const_nhds.limUnder_eq)
  · intro i hi
    have hcol : ∀ᵐ a ∂edge, ∀ n, Vertical h (U n) i a :=
      ae_all_iff.mpr fun n => (hu.admissible n).vertical i hi
    have hseg : ∀ᵐ a ∂edge, ∀ j < h, Along (fun b => (potentialLimit U).value i j (a,b))
        (fun b => (potentialLimit U).dy i j (a,b)) := by
      refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => ?_
      filter_upwards [vertical_limit (hu.values i hi j hj) (hu.vert i hi j hj)
        (hcol.mono fun _ h => fun n => (h n).along j hj)] with a ha
      exact ha.along
    filter_upwards [hcol,hseg] with a ha ha'
    refine ⟨ha',fun j hj => ?_⟩
    exact congrArg (limUnder atTop) (funext fun n => (ha n).matchEdge j hj)

theorem cellEnergy_split {u : Potential} (hu : Admissible w h u) {i j : ℕ} (hi : i < w) (hj : j < h) :
    cellEnergy u i j = (∫ z, u.dx i j z ^ 2 ∂cell) + (∫ z, u.dy i j z ^ 2 ∂cell) :=
  integral_add (hu.square i hi j hj).2.1.2 (hu.square i hi j hj).2.2.2

theorem Approach.energy_limit (hu : Approach w h U) (σ : Conductivity) :
    Tendsto (fun n => energy w h σ (U n)) atTop (𝓝 (energy w h σ (potentialLimit U))) := by
  refine tendsto_finsetSum _ (fun j hj => tendsto_finsetSum _ (fun i hi => ?_))
  replace hi := mem_range.mp hi
  replace hj := mem_range.mp hj
  simp_rw [cellEnergy_split hu.limit_admissible hi hj,
    fun n => cellEnergy_split (hu.admissible n) hi hj]
  exact tendsto_const_nhds.mul (((hu.horiz i hi j hj).square_integral).add
    (hu.vert i hi j hj).square_integral)

end Diffraction.Continuum

