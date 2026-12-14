import Diffraction.Enumeration.Factors
import Diffraction.Routing.Optics

/-! Finite masks and their multivariate binary polynomials. The equality of
ordered displacement counts is used directly, including every boundary
site and both signs of the lag. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Finset MvPolynomial Routing

variable {ι R S : Type*} [Fintype ι] [CommSemiring R] [CommSemiring S]
  {w p q : Point ι} {A B : Routing.Mask ι} {x : ι}

def index (p : Point ι) : Index ι := Finsupp.equivFunOnFinite.symm fun i => (p i).toNat
def site (a : Index ι) : Point ι := fun i => a i
def cap (w : Point ι) : Index ι := index (fun i => w i-1)

@[simp] theorem index_apply (p : Point ι) (i : ι) : index p i = (p i).toNat := by simp [index]
@[simp] theorem cap_apply (w : Point ι) (i : ι) : cap w i = (w i-1).toNat := by simp [cap]
@[simp] theorem index_site (z : Index ι) : index (site z) = z := by ext i; simp [site]

def code (R : Type*) [CommSemiring R] (A : Routing.Mask ι) : Poly ι R :=
  ∑ p ∈ A, monomial (index p) 1

def lags (A : Routing.Mask ι) := (A ×ˢ A).val.map (fun z => z.1-z.2)

theorem hom_iff_lags : Homometric A B ↔ lags A = lags B := by
  rw [Multiset.ext]
  simp only [lags,Multiset.count_map]
  rfl

theorem population (h : Homometric A B) : A.card = B.card := by
  have eq := congrArg Multiset.card (hom_iff_lags.mp h)
  simp only [lags,Multiset.card_map,← Finset.card_def,card_product] at eq
  nlinarith

/-- A difference in either mask occurs in the other, as an exact signed
vector. In particular projection to any axis has the same support. -/
theorem match_difference (h : Homometric A B) (hp : p ∈ A) (hq : q ∈ A) :
    ∃ r ∈ B, ∃ s ∈ B, r-s = p-q := by
  have hm : p-q ∈ lags A :=
    Multiset.mem_map.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩
  rw [hom_iff_lags.mp h] at hm
  obtain ⟨⟨r,s⟩,hrs,eq⟩ := Multiset.mem_map.mp hm
  exact ⟨r,(mem_product.mp hrs).1,s,(mem_product.mp hrs).2,eq⟩

def span (A : Routing.Mask ι) (h : A.Nonempty) (i : ι) : ℤ :=
  (A.image (fun z => z i)).max' (h.image _) - (A.image (fun z => z i)).min' (h.image _)

private theorem span_le (h : Homometric A B) (ha : A.Nonempty) (hb : B.Nonempty) (i : ι) :
    span A ha i ≤ span B hb i := by
  let f := fun z : Point ι => z i
  obtain ⟨p,hp,ep⟩ := mem_image.mp ((A.image f).max'_mem (ha.image f))
  obtain ⟨q,hq,eq⟩ := mem_image.mp ((A.image f).min'_mem (ha.image f))
  obtain ⟨r,hr,s,hs,e⟩ := match_difference h hp hq
  unfold span
  rw [← ep,← eq]
  have ex : f r - f s = f p - f q := congrFun e i
  rw [← ex]
  exact sub_le_sub (le_max' _ _ (mem_image_of_mem f hr)) (min'_le _ _ (mem_image_of_mem f hs))

theorem shared_spans (h : Homometric A B) (ha : A.Nonempty) (hb : B.Nonempty) (i : ι) :
    span A ha i = span B hb i :=
  le_antisymm (span_le h ha hb i) (span_le (fun d => (h d).symm) hb ha i)

@[simp] theorem code_ones (A : Routing.Mask ι) : ones (code R A) = A.card := by
  simp [code]

theorem map_code (φ : R →+* S) (A : Routing.Mask ι) :
    MvPolynomial.map φ (code R A) = code S A := by
  simp only [code,map_sum,map_monomial,map_one]

def mirror (w p : Point ι) : Point ι := fun i => w i-1-p i
def inverted (w : Point ι) (A : Routing.Mask ι) : Routing.Mask ι := A.image (mirror w)

omit [Fintype ι] in
theorem mirror_twice (w p : Point ι) : mirror w (mirror w p) = p := by
  funext i
  simp [mirror]

omit [Fintype ι] in
theorem mirror_face (w : Point ι) (h : Face p q) : Face (mirror w q) (mirror w p) := by
  obtain ⟨i,adj,rest⟩ := h
  exact ⟨i,by unfold mirror; omega,fun j hj => by simp [mirror,rest j hj]⟩

theorem inverted_cross (h : Cross x Face w A) : Cross x Face w (inverted w A) := by
  obtain ⟨p,path,exit⟩ := h
  have follow : Reach x Face (inverted w A) (mirror w p) →
      Cross x Face w (inverted w A) := by
    clear exit
    induction path with
    | @start p _ left =>
      exact fun revPath => ⟨_,revPath,by unfold mirror; omega⟩
    | next prev _ adj ih =>
      exact fun revPath => ih (.next revPath (mem_image_of_mem _ prev.mem) (mirror_face w adj))
  exact follow (.start (mem_image_of_mem _ path.mem) (by unfold mirror; omega))

/-- Every external layer of the common box meets at least one mask. -/
def Joint (w : Point ι) (A B : Routing.Mask ι) : Prop :=
  ∀ i, (∃ p ∈ A ∪ B, p i = 0) ∧ (∃ p ∈ A ∪ B, p i + 1 = w i)

variable [DecidableEq ι]

theorem site_index (hp : p ∈ box w) : site (index p) = p := by
  funext i
  simp only [site,index_apply,Int.toNat_of_nonneg (mem_box.mp hp i).1]

theorem index_bound (hp : p ∈ box w) : index p ≤ cap w := by
  intro i
  have := mem_box.mp hp i
  rw [index_apply,cap_apply]
  omega

theorem coeff_code (R : Type*) [CommSemiring R] (ha : A ⊆ box w) (z : Index ι) :
    coeff z (code R A) = if site z ∈ A then 1 else 0 := by
  rw [code,coeff_sum]
  have no (p : Point ι) (hp : p ∈ A) (ne : p ≠ site z) : index p ≠ z := by
    rintro rfl
    exact ne (site_index (ha hp)).symm
  by_cases h : site z ∈ A
  · rw [if_pos h, sum_eq_single (site z),coeff_monomial,index_site,if_pos rfl]
    · intro p hp hn
      rw [coeff_monomial,if_neg (no p hp hn)]
    · exact fun absent => False.elim (absent h)
  · rw [if_neg h]
    apply sum_eq_zero
    intro p hp
    rw [coeff_monomial,if_neg (no p hp (by rintro rfl; contradiction))]

theorem code_support [Nontrivial R] (ha : A ⊆ box w) (z : Index ι) :
    z ∈ (code R A).support ↔ site z ∈ A := by
  simp [mem_support_iff, coeff_code R ha]

theorem fits_code (R : Type*) [CommSemiring R] (ha : A ⊆ box w) : Fits (cap w) (code R A) := by
  apply fits_iff.mpr
  intro z hz
  have h : site z ∈ A := by
    by_contra no
    exact mem_support_iff.mp hz (by rw [coeff_code R ha,if_neg no])
  simpa only [index_site] using index_bound (ha h)

theorem code_eq [Nontrivial R] (ha : A ⊆ box w) (hb : B ⊆ box w)
    (e : code R A = code R B) : A = B := by
  ext p
  by_cases hp : p ∈ box w
  · have h := code_support (R:=R) ha (index p)
    rwa [e,code_support hb,site_index hp,iff_comm] at h
  · exact iff_of_false (fun h => hp (ha h)) (fun h => hp (hb h))

theorem inverted_inside (ha : A ⊆ box w) : inverted w A ⊆ box w := by
  intro y hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  exact mem_box.mpr fun i => by have := mem_box.mp (ha hp) i; unfold mirror; omega

theorem code_inverted (R : Type*) [CommSemiring R] (ha : A ⊆ box w) :
    code R (inverted w A) = rev (cap w) (code R A) := by
  rw [code,inverted,sum_image ((Function.LeftInverse.injective
    (show Function.LeftInverse (mirror w) (mirror w) from mirror_twice w)).injOn),code,map_sum]
  apply sum_congr rfl
  intro p hp
  have e : index (mirror w p) = cap w-index p := by
    ext i
    simp only [index_apply,cap_apply,mirror,Finsupp.tsub_apply]
    have := mem_box.mp (ha hp) i
    omega
  rw [rev_term,e]

private theorem code_lags (R : Type*) [CommSemiring R] (ha : A ⊆ box w) :
    code R A * rev (cap w) (code R A) =
    ((lags A).map (fun z => monomial (index (fun i => w i-1 + z i)) (1:R))).sum := by
  rw [lags,Multiset.map_map]
  change _ = ∑ z ∈ A ×ˢ A, monomial (index (fun i => w i-1 + (z.1-z.2) i)) (1:R)
  rw [code,map_sum,sum_product,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  have e : index p + (cap w - index q) = index (fun i => w i-1+(p-q) i) := by
    ext i
    simp only [index_apply,cap_apply,Finsupp.tsub_apply,Finsupp.add_apply,Pi.sub_apply]
    have := mem_box.mp (ha hq) i
    have := mem_box.mp (ha hp) i
    omega
  rw [rev_term,monomial_mul,one_mul,e]

theorem autocorrelation (R : Type*) [CommSemiring R] (ha : A ⊆ box w) (hb : B ⊆ box w)
    (h : Homometric A B) :
    code R A * rev (cap w) (code R A) = code R B * rev (cap w) (code R B) := by
  rw [code_lags R ha,code_lags R hb,hom_iff_lags.mp h]

theorem touch_code [Nontrivial R] (ha : A ⊆ box w) (hp : p ∈ A) (i : ι) :
    Touch (code R A) i (p i).toNat := by
  refine ⟨index p,?_,index_apply p i⟩
  rw [code_support ha,site_index (ha hp)]
  exact hp

theorem tight_codes (R : Type*) [CommSemiring R] [Nontrivial R]
    (ha : A ⊆ box w) (hb : B ⊆ box w) (joint : Joint w A B) :
    TightPair (cap w) (code R A) (code R B) := by
  intro i
  have any (p : Point ι) (hp : p ∈ A ∪ B) :
      Touch (code R A) i (p i).toNat ∨ Touch (code R B) i (p i).toNat :=
    (mem_union.mp hp).imp (fun h => touch_code ha h i) (fun h => touch_code hb h i)
  obtain ⟨⟨p,hp,left⟩,⟨q,hq,right⟩⟩ := joint i
  constructor
  · simpa only [left,Int.toNat_zero] using any p hp
  · rw [cap_apply,show w i-1 = q i by omega]
    exact any q hq

theorem mask_factorization (ha : A ⊆ box w) (hb : B ⊆ box w)
    (joint : Joint w A B) (h : Homometric A B) (ne : A.Nonempty) :
    ∃ u v U V, Factors (cap w) (code ℤ A) (code ℤ B) u v U V ∧
      IsRelPrime V (rev v V) ∧ Primitive U ∧ Primitive V := by
  have pop : ones (code ℤ A) = ones (code ℤ B) := by
    rw [code_ones,code_ones,population h]
  have pos : ones (code ℤ A) ≠ 0 := by
    rw [code_ones]
    have := card_pos.mpr ne
    omega
  obtain ⟨u,v,U,V,f,cp⟩ := factor_padded (fits_code ℤ ha) (fits_code ℤ hb)
    (tight_codes ℤ ha hb joint) (autocorrelation ℤ ha hb h) pop pos
  obtain ⟨p,hp⟩ := ne
  have bit : coeff (index p) (U*V) = 1 := by
    rw [← f.first,coeff_code ℤ ha,site_index (ha hp),if_pos hp]
  exact ⟨u,v,U,V,f,cp,primitive_factor bit,primitive_factor (a:=index p) (Q:=U) (by rw [mul_comm]; exact bit)⟩

end Diffraction.Enumeration
