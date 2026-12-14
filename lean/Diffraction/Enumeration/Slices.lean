import Diffraction.Enumeration.Masks

/-! Exact slices of integer and binary products. The same multiplication
lemma proves first-face cancellation and the flat-factor section rule. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open MvPolynomial Finset Routing
variable {ι R : Type*} [CommSemiring R] {d u v : Index ι} {x : ι}
  {P Q U V : Poly ι R}

def select (f : Index ι → Prop) [DecidablePred f] : Poly ι R →+ Poly ι R where
  toFun P := AddMonoidAlgebra.ofCoeff ((AddMonoidAlgebra.coeff P).filter f)
  map_zero' := by
    apply AddMonoidAlgebra.ext
    rw [AddMonoidAlgebra.coeff_ofCoeff,AddMonoidAlgebra.coeff_zero,Finsupp.filter_zero]
  map_add' := by
    intro P Q
    apply AddMonoidAlgebra.ext
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.filter_add]

theorem coeff_select (f : Index ι → Prop) [DecidablePred f] (P : Poly ι R) (a : Index ι) :
    coeff a (select f P) = if f a then coeff a P else 0 :=
  Finsupp.filter_apply f (AddMonoidAlgebra.coeff P) a

theorem select_term (f : Index ι → Prop) [DecidablePred f] (a : Index ι) (r : R) :
    select f (monomial a r) = if f a then monomial a r else 0 := by
  classical
  apply MvPolynomial.ext
  intro z
  rw [coeff_select]
  by_cases he : a = z
  · subst z
    split <;> simp
  · by_cases hf : f a <;> simp [coeff_monomial,he,hf]

theorem select_mul (f g h : Index ι → Prop) [DecidablePred f]
    [DecidablePred g] [DecidablePred h] (P Q : Poly ι R)
    (rule : ∀ a ∈ P.support, ∀ b ∈ Q.support, f (a+b) ↔ g a ∧ h b) :
    select f (P*Q) = select g P * select h Q := by
  rw [← support_sum_monomial_coeff P, ← support_sum_monomial_coeff Q]
  simp_rw [map_sum,sum_mul,mul_sum,map_sum]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [monomial_mul,select_term,select_term,select_term]
  by_cases ga : g a <;> by_cases hb' : h b <;>
    simp [rule a ha b hb,ga,hb',monomial_mul]

theorem fits_select (f : Index ι → Prop) [DecidablePred f] (hp : Fits d P) :
    Fits d (select f P) := by
  apply fits_iff.mpr
  intro z hz
  rw [mem_support_iff,coeff_select] at hz
  split at hz
  · exact hp.bound (mem_support_iff.mpr hz)
  · contradiction

abbrev front (x : ι) : Poly ι R →+ Poly ι R := select (fun a => a x = 0)

theorem first_mul (x : ι) (P Q : Poly ι R) : front x (P*Q) = front x P * front x Q :=
  select_mul _ _ _ _ _ (fun a _ b _ => by rw [Finsupp.add_apply]; omega)

theorem first_nonzero (hp : Touch P x 0) : front x P ≠ 0 := by
  obtain ⟨a,ha,e⟩ := hp
  intro h
  have hc := congrArg (coeff a) h
  rw [front,coeff_select,if_pos e,coeff_zero] at hc
  exact mem_support_iff.mp ha hc

theorem first_reverse (hp : Fits d P) (h : front x P = front x (rev d P))
    (a : Index ι) (ha : a ≤ d) (zero : a x = 0) : coeff a P = coeff (d-a) P := by
  have he := congrArg (coeff a) h
  rw [front,coeff_select,coeff_select,if_pos zero,if_pos zero,coeff_rev hp ha] at he
  exact he

theorem equal_of_narrow (hp : Fits d P) (h : front x P = front x (rev d P))
    (small : d x ≤ 1) : P = rev d P := by
  apply MvPolynomial.ext
  intro a
  by_cases ha : a ≤ d
  · rw [coeff_rev hp ha]
    by_cases low : a x = 0
    · exact first_reverse hp h a ha low
    have high : (d-a) x = 0 := by rw [Finsupp.tsub_apply]; omega
    have mirror := first_reverse hp h (d-a) (sub_bound d a) high
    rw [twice_sub ha] at mirror
    exact mirror.symm
  · rw [hp.zero ha,(fits_rev d P).zero ha]

section Domain
variable {R : Type*} [CommRing R] [IsDomain R] {P Q U V : Poly ι R}

theorem Factors.contacts (h : Factors d P Q u v U V) (left : Touch P x 0)
    (e : front x P = front x Q) : front x V = front x (rev v V) := by
  rw [h.first] at left
  rw [h.first,h.second,first_mul,first_mul] at e
  exact mul_left_cancel₀ (first_nonzero left.lower.1) e

theorem Factors.wide (h : Factors d P Q u v U V) (left : Touch P x 0)
    (e : front x P = front x Q) (diff : P ≠ Q) : 2 ≤ v x := by
  by_contra! small
  have flip := equal_of_narrow h.fitV (h.contacts left e) (by omega)
  exact diff (h.first.trans ((congrArg (U * ·) flip).trans h.second.symm))

end Domain

/-- Select arbitrary coordinates of a section. For example, fixing all
but one coordinate gives a line. -/
def On (s : Finset ι) (a z : Index ι) : Prop := ∀ i ∈ s, z i = a i

instance onDec (s : Finset ι) (a z : Index ι) : Decidable (On s a z) := by
  unfold On
  infer_instance

abbrev slice (s : Finset ι) (a : Index ι) : Poly ι R →+ Poly ι R := select (On s a)

def Flat (s : Finset ι) (v : Index ι) : Prop := ∀ i ∈ s, v i = 0

theorem slice_mul {s : Finset ι} (flat : Flat s v) (fit : Fits v V)
    (a : Index ι) (U : Poly ι R) : slice s a (U*V) = slice s a U * V := by
  have all : select (fun _ : Index ι => True) V = V := by
    apply MvPolynomial.ext
    intro z
    rw [coeff_select,if_pos trivial]
  apply Eq.trans _ (congrArg (slice s a U * ·) all)
  apply select_mul
  intro z _ y hy
  have eq (i : ι) (hi : i ∈ s) : (z+y) i = z i := by
    have := fit.bound hy i
    have := flat i hi
    rw [Finsupp.add_apply]
    omega
  exact ⟨fun h => ⟨fun i hi => (eq i hi).symm.trans (h i hi),trivial⟩,
    fun h i hi => (eq i hi).trans (h.1 i hi)⟩

variable [Fintype ι] [DecidableEq ι] {A B : Routing.Mask ι} {w : Point ι}

theorem first_code (R : Type*) [CommSemiring R] (ha : A ⊆ box w) (hb : B ⊆ box w)
    (h : Match x w A B) : front x (code R A) = front x (code R B) := by
  apply MvPolynomial.ext
  intro a
  rw [front,coeff_select,coeff_select,coeff_code R ha,coeff_code R hb]
  by_cases e : a x = 0
  · simp only [h (site a) (.inl (by simp [site,e]))]
  · rw [if_neg e,if_neg e]

omit [DecidableEq ι] in
theorem slice_code (R : Type*) [CommSemiring R] (s : Finset ι)
    (a : Index ι) (A : Routing.Mask ι) :
    slice s a (code R A) = code R (A.filter (fun p => On s a (index p))) := by
  rw [code, map_sum, code, sum_filter]
  apply sum_congr rfl
  intro p _
  exact select_term _ _ _

end Diffraction.Enumeration
