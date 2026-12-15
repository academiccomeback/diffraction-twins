import Diffraction.Atlas.ReturnProblem
import Diffraction.Enumeration.ProductsProof

/-! Excluding nearby returns requires arbitrary support inside the box.
A simultaneous empty outer layer in a transverse direction is allowed.
Assign all the padding of that kind to the unchanged factor. The flipped
factor still fills its bound on one side before reduction modulo two. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas.P25
open Finset MvPolynomial Routing Enumeration Enumeration.Manifest Enumeration.Grid
open Enumeration.Matrix

variable {d u v : Index Axis} {P Q : Poly Axis ℤ}

/-- Use the maximum of both reduced degrees as the box of reversal.
This removes the joint tightness hypothesis in the normalization argument. -/
theorem padded (hp : Fits d P) (hq : Fits d Q)
    (eq : P * rev d P = Q * rev d Q)
    (pop : Enumeration.ones P = Enumeration.ones Q) (positive : Enumeration.ones P ≠ 0) :
    ∃ u v U V, Factors d P Q u v U V := by
  have hp' : P ≠ 0 := ne_zero_of_map positive
  have hq' : Q ≠ 0 := ne_zero_of_map (show Enumeration.ones Q ≠ 0 by rwa [← pop])
  obtain ⟨V,W,U,cp,hpU,hqU⟩ := UniqueFactorizationMonoid.exists_reduced_factors P hp' Q
  subst P Q
  have hu : U ≠ 0 := left_ne_zero_of_mul hp'
  have hv : V ≠ 0 := right_ne_zero_of_mul hp'
  have hw : W ≠ 0 := right_ne_zero_of_mul hq'
  let v : Index Axis := Finsupp.equivFunOnFinite.symm
    (fun i => max (degreeOf i V) (degreeOf i W))
  let u := d-v
  have veq (i : Axis) : v i = max (degreeOf i V) (degreeOf i W) := by simp [v]
  have bound (i : Axis) : degreeOf i U + v i ≤ d i := by
    have a := hp i
    have b := hq i
    rw [degree_product i hu hv] at a
    rw [degree_product i hu hw] at b
    rw [veq]
    omega
  have split : u+v = d := by
    ext i
    rw [Finsupp.add_apply,show u = d-v from rfl,Finsupp.tsub_apply]
    have := bound i
    omega
  have fitU : Fits u U := by
    intro i
    rw [show u = d-v from rfl,Finsupp.tsub_apply]
    have := bound i
    omega
  have fitV : Fits v V := fun i => by rw [veq]; exact le_max_left _ _
  have fitW : Fits v W := fun i => by rw [veq]; exact le_max_right _ _
  have full (i : Axis) : v i ≤ degreeOf i V ∨ v i ≤ degreeOf i W := by
    rw [veq]
    omega
  have residual : V * rev v V = W * rev v W := by
    apply mul_left_cancel₀ (mul_ne_zero hu (rev_ne_zero fitU hu))
    rw [← split,rev_mul fitU fitV,rev_mul fitU fitW,
      mul_mul_mul_comm U V,mul_mul_mul_comm U W] at eq
    exact eq
  rw [map_mul,map_mul] at pop
  rw [map_mul] at positive
  have same := mul_left_cancel₀ (left_ne_zero_of_mul positive) pop
  have e := reduced_reverse hv hw fitW full cp residual same (right_ne_zero_of_mul positive)
  exact ⟨u,v,U,V,split,fitU,fitV,rfl,by rw [e]⟩

/-- At least one occupied contact site suffices. Cases with no occupied
contacts on either side are handled separately by the small residual
edit ball after all old electrode sites have been removed. -/
def HasEnd (s : Shape) (A : Routing.Mask Axis) :=
  ∃ p ∈ A, p 0 = 0 ∨ p 0 + 1 = dims s 0

structure Hard (x : Entry) (k : ℕ) (A B : Routing.Mask Axis) : Prop where
  optical : Optical x k A B
  contacts : Match 0 (dims x.s) A B
  present : HasEnd x.s A
  different : A ≠ B
  asymmetric : inverted (dims x.s) A ≠ B

/-- Each instance must pass the signed tests. Only the parity reductions
are enumerated. An occupied contact on either side suffices for the
equation tying the first and last faces of the reversed factor. -/
structure Instance (x : Entry) (k : ℕ) (A B : Routing.Mask Axis)
    (u v : Index Axis) (U V : Poly Axis ℤ) : Prop where
  problem : Hard x k A B
  positive : ∀ i, 0 < dims x.s i
  signed : Factors (cap (dims x.s)) (code ℤ A) (code ℤ B) u v U V
  binary : Factors (cap (dims x.s)) (code Bit A) (code Bit B) u v (parity U) (parity V)
  inputs : Inputs u v (parity U) (parity V)
  wide : 2 ≤ v 0
  edge : Touch (parity U) 0 0 ∨ Touch (parity U) 0 (u 0)
  ends : Touch (parity V) 0 0
  neU : parity U ≠ rev u (parity U)
  neV : parity V ≠ rev v (parity V)

variable {x : Entry} {k : ℕ} {A B : Routing.Mask Axis}

theorem in_mirror {w p : Point Axis} :
    p ∈ inverted w A ↔ mirror w p ∈ A := by
  constructor
  · intro hm
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
    rwa [mirror_twice]
  · exact fun h => mem_image.mpr ⟨_,h,mirror_twice _ _⟩

theorem frame (h : Hard x k A B) : ∃ u v U V, Instance x k A B u v U V := by
  have ha := h.optical.insideP
  have hb := h.optical.insideQ
  obtain ⟨p,hp,endp⟩ := h.present
  have pos (i : Axis) : 0 < dims x.s i := by have := mem_box.mp (ha hp) i; omega
  have pop : Enumeration.ones (code ℤ A) = Enumeration.ones (code ℤ B) := by
    rw [code_ones,code_ones,population h.optical.same]
  have nz : Enumeration.ones (code ℤ A) ≠ 0 := by
    rw [code_ones]
    have := card_pos.mpr (show A.Nonempty from ⟨p,hp⟩)
    omega
  obtain ⟨u,v,U,V,f⟩ := padded (fits_code ℤ ha) (fits_code ℤ hb)
    (autocorrelation ℤ ha hb h.optical.same) pop nz
  have b := f.change_ring (Int.castRingHom Bit)
  rw [map_code,map_code] at b
  have g : Factors (cap (dims x.s)) (code Bit A) (code Bit B) u v (parity U) (parity V) := b
  have hq := (h.contacts p endp).mp hp
  have diff : code Bit A ≠ code Bit B := fun eq => h.different (code_eq ha hb eq)
  have neV : parity V ≠ rev v (parity V) :=
    fun e => diff (g.first.trans ((congrArg (parity U * ·) e).trans g.second.symm))
  have faces : front 0 (parity V) = front 0 (rev v (parity V)) ∧
      (Touch (parity U) 0 0 ∨ Touch (parity U) 0 (u 0)) ∧ Touch (parity V) 0 0 := by
    rcases endp with left | right
    · have low : Touch (code Bit A) 0 0 := by simpa [left] using touch_code (R:=Bit) ha hp 0
      have other : Touch (code Bit B) 0 0 := by simpa [left] using touch_code (R:=Bit) hb hq 0
      refine ⟨g.contacts low (first_code Bit ha hb h.contacts),.inl ?_,
        (g.left_face low other).1⟩
      rw [g.first] at low
      exact low.lower.1
    · let w := dims x.s
      have inv : Match 0 w (inverted w B) (inverted w A) := by
        intro q e
        rw [in_mirror,in_mirror]
        exact (h.contacts _ (by change mirror w q 0 = 0 ∨ mirror w q 0 + 1 = w 0
                                unfold mirror; omega)).symm
      have back : Factors (cap w) (code Bit (inverted w B)) (code Bit (inverted w A)) u v
          (rev u (parity U)) (parity V) :=
        ⟨g.split,fits_rev _ _,g.fitV,(code_inverted _ hb).trans g.flipped.1,
          (code_inverted _ ha).trans g.flipped.2⟩
      have reflec : mirror w p 0 = 0 := by unfold mirror w; omega
      have low : Touch (code Bit (inverted w B)) 0 0 := by
        simpa [reflec] using touch_code (R:=Bit) (inverted_inside hb)
          (show mirror w p ∈ inverted w B from mem_image_of_mem _ hq) 0
      have other : Touch (code Bit (inverted w A)) 0 0 := by
        simpa [reflec] using touch_code (R:=Bit) (inverted_inside ha)
          (show mirror w p ∈ inverted w A from mem_image_of_mem _ hp) 0
      refine ⟨back.contacts low (first_code Bit (inverted_inside hb) (inverted_inside ha) inv),
        .inr ?_,(back.left_face low other).1⟩
      rw [back.first] at low
      simpa using low.lower.1.reflect g.fitU
  refine ⟨u,v,U,V,h,pos,f,g,⟨g.fitU,g.fitV,faces.1⟩,?_,faces.2.1,faces.2.2,?_,neV⟩
  · by_contra! narrow
    exact neV (equal_of_narrow g.fitV faces.1 (by omega))
  · intro pal
    have eq : code Bit (inverted (dims x.s) A) = code Bit B := by
      rw [code_inverted _ ha,g.flipped.2,← pal,g.second]
    exact h.asymmetric (code_eq (inverted_inside ha) hb eq)

end Diffraction.Atlas.P25
