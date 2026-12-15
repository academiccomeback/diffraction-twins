import Diffraction.Recovery.RowBalance

/-!
# Linewise Sobolev fields with either electrode orientation

`Linewise` specifies square integrability, the absolutely continuous
representatives along almost all coordinate lines, and matching traces
at the common edges. It does not prescribe any exterior trace.
`Transverse` fixes the bottom and top traces for the reciprocal problem.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Stokes

def row (F : Chart) (j : ℕ) : Row := fun i => F i j

structure Linewise (w h : ℕ) (u : Potential) : Prop where
  square : ∀ i < w, ∀ j < h, SquareIntegrable (u.value i j) ∧
    SquareIntegrable (u.dx i j) ∧ SquareIntegrable (u.dy i j)
  horizontal : ∀ j < h, ∀ᵐ y ∂edge, RowLine w (row u.value j) (row u.dx j) y
  vertical : ∀ i < w, ∀ᵐ x ∂edge, Vertical h u i x

structure Transverse (w h : ℕ) (u : Potential) : Prop extends Linewise w h u where
  bottom : ∀ i < w, ∀ᵐ x ∂edge, u.value i 0 (x,0) = 0
  top : ∀ i < w, ∀ᵐ x ∂edge, u.value i (h-1) (x,1) = 1

variable {w h i j : ℕ} {u v : Potential}

theorem Admissible.linewise (hu : Admissible w h u) : Linewise w h u :=
  ⟨hu.square,fun j hj => (hu.horizontal j hj).mono fun _ h => ⟨h.along,h.matchEdge⟩,hu.vertical⟩

theorem Linewise.xrow (hu : Linewise w h u) (hj : j < h) :
    XRow w (row u.value j) (row u.dx j) :=
  ⟨fun i hi => (hu.square i hi j hj).1,fun i hi => (hu.square i hi j hj).2.1,hu.horizontal j hj⟩

theorem Linewise.regular (hu : Linewise w h u) (hi : i < w) (hj : j < h) :
    Regular (u.value i j) (u.dy i j) :=
  ⟨(hu.square i hi j hj).1,(hu.square i hi j hj).2.2,
    (hu.vertical i hi).mono fun _ h => h.along _ hj⟩

def difference (u v : Potential) : Potential where
  value i j z := u.value i j z - v.value i j z
  dx i j z := u.dx i j z - v.dx i j z
  dy i j z := u.dy i j z - v.dy i j z

theorem Linewise.sub (hu : Linewise w h u) (hv : Linewise w h v) :
    Linewise w h (difference u v) := by
  constructor
  · intro i hi j hj
    obtain ⟨au,bu,cu⟩ := hu.square i hi j hj
    obtain ⟨av,bv,cv⟩ := hv.square i hi j hj
    exact ⟨au.sub av,bu.sub bv,cu.sub cv⟩
  · intro j hj
    filter_upwards [hu.horizontal j hj,hv.horizontal j hj] with y hy hy'
    refine ⟨fun i hi => (hy.along i hi).sub (hy'.along i hi), ?_⟩
    intro i hi
    exact congrArg₂ (· - ·) (hy.matchEdge i hi) (hy'.matchEdge i hi)
  · intro i hi
    filter_upwards [hu.vertical i hi,hv.vertical i hi] with x hx hx'
    refine ⟨fun j hj => (hx.along j hj).sub (hx'.along j hj), ?_⟩
    intro j hj
    exact congrArg₂ (· - ·) (hx.matchEdge j hj) (hx'.matchEdge j hj)

def affinePlane (a b : ℝ) : Potential where
  value i j z := a * (i + z.1) + b * (j + z.2)
  dx _ _ _ := a
  dy _ _ _ := b

theorem affineLinewise (w h : ℕ) (a b : ℝ) : Linewise w h (affinePlane a b) := by
  constructor
  · intro i _ j _
    refine ⟨square_continuous ?_,square_continuous continuous_const,
      square_continuous continuous_const⟩
    unfold affinePlane
    fun_prop
  · intro j _
    apply ae_of_all
    intro y
    constructor
    · intro i _
      refine ⟨integrable_const _,fun t ht => ?_⟩
      simp only [row,affinePlane,setIntegral_const,Measure.real,Real.volume_Icc,
        sub_zero,ENNReal.toReal_ofReal ht.1,smul_eq_mul]
      ring
    · intro i _
      simp [row,affinePlane]
  · intro i _
    apply ae_of_all
    intro x
    constructor
    · intro j _
      refine ⟨integrable_const _,fun t ht => ?_⟩
      simp only [affinePlane,setIntegral_const,Measure.real,Real.volume_Icc,
        sub_zero,ENNReal.toReal_ofReal ht.1,smul_eq_mul]
      ring
    · intro j _
      simp [affinePlane]

namespace Stokes

def zeroX (w h : ℕ) (u : Potential) : Prop := ∀ j < h, grounded w (row u.value j)

def zeroY (w h : ℕ) (u : Potential) : Prop :=
  ∀ i < w, ∀ᵐ x ∂edge, u.value i 0 (x,0) = 0 ∧ u.value i (h-1) (x,1) = 0

theorem subtract_x (hw : 0 < w) (hu : Admissible w h u) :
    zeroX w h (difference u (affinePlane (1/w) 0)) := by
  intro j hj
  filter_upwards [hu.horizontal j hj] with y hy
  have eq : ((w-1:ℕ) : ℝ)+1 = w := by rw [← Nat.cast_succ,show (w-1).succ = w by omega]
  simp [difference,row,affinePlane,hy.left,hy.right,eq,show (w:ℝ) ≠ 0 by positivity]

theorem subtract_y (hh : 0 < h) (hv : Transverse w h v) :
    zeroY w h (difference v (affinePlane 0 (1/h))) := by
  intro i hi
  filter_upwards [hv.bottom i hi,hv.top i hi] with x hx hx'
  have eq : ((h-1:ℕ) : ℝ)+1 = h := by rw [← Nat.cast_succ,show (h-1).succ = h by omega]
  simp [difference,affinePlane,hx,hx',eq,show (h:ℝ) ≠ 0 by positivity]

end Stokes
end Diffraction.Continuum

