import Diffraction.Enumeration.Reverse

/-! A common factor and a padded reversed factor. Factor the two original
polynomials *in their shared box*. Working with their joint extreme layers
absorbs both lower corners into the reversed factor. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Finset MvPolynomial

variable {ι R : Type*} [CommSemiring R] {d u v : Index ι} {i : ι} {n : ℕ}
  {P Q U V : Poly ι R}

def Tight (d : Index ι) (P : Poly ι R) : Prop :=
  ∀ i, Touch P i 0 ∧ Touch P i (d i)

def TightPair (d : Index ι) (P Q : Poly ι R) : Prop :=
  ∀ i, (Touch P i 0 ∨ Touch Q i 0) ∧ (Touch P i (d i) ∨ Touch Q i (d i))

structure Factors (d : Index ι) (P Q : Poly ι R) (u v : Index ι) (U V : Poly ι R) : Prop where
  split : u + v = d
  fitU : Fits u U
  fitV : Fits v V
  first : P = U * V
  second : Q = U * rev v V

theorem Touch.reflect (h : Touch (rev d P) i n) (hp : Fits d P) :
    Touch P i (d i-n) := by
  obtain ⟨z,hz,e⟩ := h
  have le := (fits_rev d P).bound hz
  refine ⟨d-z,?_,by rw [Finsupp.tsub_apply,e]⟩
  rw [mem_support_iff,← coeff_rev hp le]
  exact mem_support_iff.mp hz

theorem Touch.lower (h : Touch (U*V) i 0) : Touch U i 0 ∧ Touch V i 0 := by
  classical
  obtain ⟨z,hz,e⟩ := h
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul U V hz)
  rw [Finsupp.add_apply] at e
  exact ⟨⟨a,ha,by omega⟩,⟨b,hb,by omega⟩⟩

theorem Touch.upper (h : Touch (U*V) i (u i + v i)) (hu : Fits u U) (hv : Fits v V) :
    Touch U i (u i) ∧ Touch V i (v i) := by
  classical
  obtain ⟨z,hz,e⟩ := h
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul U V hz)
  have := hu.bound ha i
  have := hv.bound hb i
  rw [Finsupp.add_apply] at e
  exact ⟨⟨a,ha,by omega⟩,⟨b,hb,by omega⟩⟩

theorem Factors.extremes (h : Factors d P Q u v U V) (tight : TightPair d P Q) :
    Tight u U ∧ ∀ i, Touch V i 0 ∨ Touch V i (v i) := by
  rw [h.first,h.second,← h.split] at tight
  constructor
  · intro i
    obtain ⟨low,high⟩ := tight i
    rw [Finsupp.add_apply] at high
    constructor
    · exact low.elim (fun a => a.lower.1) (fun b => b.lower.1)
    · exact high.elim (fun a => (a.upper h.fitU h.fitV).1)
        (fun b => (b.upper h.fitU (fits_rev v V)).1)
  · intro i
    rcases (tight i).1 with low | low
    · exact .inl low.lower.2
    · exact .inr (by simpa using low.lower.2.reflect h.fitV)

theorem Factors.left_face (h : Factors d P Q u v U V) (left : Touch P i 0)
    (right : Touch Q i 0) : Touch V i 0 ∧ Touch V i (v i) := by
  rw [h.first] at left
  rw [h.second] at right
  exact ⟨left.lower.2,by simpa using right.lower.2.reflect h.fitV⟩

theorem Factors.flipped (h : Factors d P Q u v U V) :
    rev d Q = rev u U * V ∧ rev d P = rev u U * rev v V := by
  rw [← h.split,h.first,h.second,rev_mul h.fitU h.fitV,
    rev_mul h.fitU (fits_rev v V),rev_rev h.fitV]
  exact ⟨rfl,rfl⟩

theorem TightPair.upper (h : TightPair d P Q) (i : ι) :
    d i ≤ degreeOf i P ∨ d i ≤ degreeOf i Q := by
  rcases (h i).2 with ⟨a,ha,he⟩ | ⟨a,ha,he⟩
  · exact .inl (he ▸ le_degreeOf_of_mem_support i ha)
  · exact .inr (he ▸ le_degreeOf_of_mem_support i ha)

section Domain
variable {R : Type*} [CommRing R] [IsDomain R] {P Q V : Poly ι R}

/-- No extra nonconstant common quotient can fit into both reversed
factors. In each coordinate at least one of V and W already fills the box. -/
private theorem constant_quotient {W H : Poly ι R}
    (hv : V ≠ 0) (hw : W ≠ 0) (hh : H ≠ 0)
    (full : ∀ i, v i ≤ degreeOf i V ∨ v i ≤ degreeOf i W)
    (h₁ : rev v W = V*H) (h₂ : rev v V = W*H) : H = C (coeff 0 H) := by
  apply constant_of_degree
  intro i
  have upperV := fits_rev v W i
  have upperW := fits_rev v V i
  rw [h₁,degree_product i hv hh] at upperV
  rw [h₂,degree_product i hw hh] at upperW
  have := full i
  omega

/-- After canceling the common factor, coprimality forces exact reversal.
The equality of nonzero evaluations at all ones fixes the constant. -/
private theorem reduced_reverse [UniqueFactorizationMonoid R] {W : Poly ι R}
    (hv : V ≠ 0) (hw : W ≠ 0) (fitW : Fits v W)
    (full : ∀ i, v i ≤ degreeOf i V ∨ v i ≤ degreeOf i W)
    (cp : IsRelPrime V W) (eq : V*rev v V = W*rev v W)
    (pop : ones V = ones W) (positive : ones V ≠ 0) : W = rev v V := by
  have dv : V ∣ rev v W :=
    cp.dvd_of_dvd_mul_left (eq ▸ dvd_mul_right V (rev v V))
  obtain ⟨H,h₁⟩ := dv
  have h₂ : rev v V = W * H := by
    apply mul_left_cancel₀ hv
    rw [eq,h₁]
    ac_rfl
  have hh : H ≠ 0 := by
    intro hz
    exact rev_ne_zero fitW hw (by rw [h₁,hz,mul_zero])
  have constant := constant_quotient hv hw hh full h₁ h₂
  have e := congrArg ones h₁
  rw [ones_rev,map_mul,← pop] at e
  have atOne : ones H = 1 := mul_left_cancel₀ positive (by rw [← e,mul_one])
  have hone : H = 1 := by
    conv_lhs => rw [constant,C_apply]
    rw [constant,C_apply,ones_term] at atOne
    rw [atOne,← C_apply,map_one]
  rw [h₂,hone,mul_one]

/-- Full signed-factor reduction for two jointly tight masks. This does
not assume either individual mask is tight. -/
theorem factor_padded [Fintype ι] [UniqueFactorizationMonoid R]
    (hp : Fits d P) (hq : Fits d Q) (tight : TightPair d P Q)
    (eq : P * rev d P = Q * rev d Q)
    (pop : ones P = ones Q) (positive : ones P ≠ 0) :
    ∃ u v U V, Factors d P Q u v U V ∧ IsRelPrime V (rev v V) := by
  have hp' : P ≠ 0 := ne_zero_of_map positive
  have hq' : Q ≠ 0 := ne_zero_of_map (show ones Q ≠ 0 by rwa [← pop])
  obtain ⟨V,W,U,cp,hpU,hqU⟩ := UniqueFactorizationMonoid.exists_reduced_factors P hp' Q
  subst P Q
  have hu : U ≠ 0 := left_ne_zero_of_mul hp'
  have hv : V ≠ 0 := right_ne_zero_of_mul hp'
  have hw : W ≠ 0 := right_ne_zero_of_mul hq'
  let u : Index ι := Finsupp.equivFunOnFinite.symm (fun i => degreeOf i U)
  let v := d-u
  have ueq (i : ι) : u i = degreeOf i U := by simp [u]
  have veq (i : ι) : v i = d i-degreeOf i U := by rw [show v = d-u from rfl,
    Finsupp.tsub_apply,ueq]
  have bound (i : ι) : degreeOf i U + degreeOf i V ≤ d i ∧ degreeOf i U + degreeOf i W ≤ d i :=
    ⟨by rw [← degree_product i hu hv]; exact hp i,
     by rw [← degree_product i hu hw]; exact hq i⟩
  have split : u+v = d := by
    ext i
    rw [Finsupp.add_apply,ueq,veq]
    have := bound i
    omega
  have fitU : Fits u U := fun i => (ueq i).ge
  have fitV : Fits v V := by
    intro i
    rw [veq]
    have := bound i
    omega
  have fitW : Fits v W := by
    intro i
    rw [veq]
    have := bound i
    omega
  have full (i : ι) : v i ≤ degreeOf i V ∨ v i ≤ degreeOf i W := by
    have h := tight.upper i
    rw [degree_product i hu hv,degree_product i hu hw] at h
    rw [veq]
    omega
  have residual : V * rev v V = W * rev v W := by
    apply mul_left_cancel₀ (mul_ne_zero hu (rev_ne_zero fitU hu))
    rw [← split, rev_mul fitU fitV,rev_mul fitU fitW,
      mul_mul_mul_comm U V, mul_mul_mul_comm U W] at eq
    exact eq
  rw [map_mul,map_mul] at pop
  rw [map_mul] at positive
  have same := mul_left_cancel₀ (left_ne_zero_of_mul positive) pop
  have e := reduced_reverse hv hw fitW full cp residual same (right_ne_zero_of_mul positive)
  exact ⟨u,v,U,V,⟨split,fitU,fitV,rfl,by rw [e]⟩,by rwa [← e]⟩

end Domain

/-- A constant dividing either integer factor must divide each coefficient
of the product. A single unit coefficient therefore proves primitivity. -/
def Primitive (P : Poly ι ℤ) : Prop := ∀ r : ℤ, C r ∣ P → IsUnit r

theorem primitive_factor {P Q : Poly ι ℤ} {a : Index ι} (h : coeff a (P*Q) = 1) :
    Primitive P := by
  intro r hr
  obtain ⟨T,ht⟩ := dvd_mul_of_dvd_left hr Q
  rw [ht,coeff_C_mul] at h
  exact isUnit_of_dvd_one ⟨coeff a T,h.symm⟩

end Diffraction.Enumeration
