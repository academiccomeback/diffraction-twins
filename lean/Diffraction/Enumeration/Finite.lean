import Diffraction.Enumeration.Parity

/-! A finite superset of the candidate masks. Enumerate a fully specified
first factor and a second factor with its last electrode face omitted.
Complete that face by reflection and convolve over the two-element field. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Finset MvPolynomial Routing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι}
  {d u v a : Index ι} {U V : Poly ι Bit}

abbrev Digits (d : Index ι) := (i : ι) → Fin (d i+1)

def pack {d : Index ι} (t : Digits d) : Index ι :=
  Finsupp.equivFunOnFinite.symm fun i => (t i).val

def indices (d : Index ι) : Finset (Index ι) := (univ : Finset (Digits d)).image pack

@[simp] theorem mem_indices : a ∈ indices d ↔ a ≤ d := by
  rw [indices,mem_image]
  constructor
  · rintro ⟨t,_,rfl⟩
    intro i
    simpa [pack] using Nat.le_of_lt_succ (t i).isLt
  · intro h
    refine ⟨fun i => ⟨a i,Nat.lt_succ_of_le (h i)⟩,mem_univ _,?_⟩
    ext i
    simp [pack]

theorem card_indices (d : Index ι) : (indices d).card = ∏ i, (d i+1) := by
  have inj : Function.Injective (pack (d:=d)) := by
    intro a b e
    funext i
    apply Fin.ext
    simpa only [pack,Finsupp.equivFunOnFinite_symm_apply_apply] using DFunLike.congr_fun e i
  rw [indices,card_image_of_injective _ inj,card_univ,Fintype.card_pi]
  simp

def form (S : Finset (Index ι)) : Poly ι Bit := ∑ z ∈ S, monomial z 1

omit [Fintype ι] [DecidableEq ι] in
theorem form_support (U : Poly ι Bit) : form U.support = U := by
  conv_rhs => rw [← support_sum_monomial_coeff U]
  exact sum_congr rfl fun z hz => by rw [bit_one (mem_support_iff.mp hz)]

abbrev trim (x : ι) (v : Index ι) : Poly ι Bit →+ Poly ι Bit :=
  select (fun z => z x < v x)

def fill (x : ι) (v : Index ι) (W : Poly ι Bit) := W + rev v (front x W)

omit [Fintype ι] [DecidableEq ι] in
/-- Filling the unassigned last face recovers all the missing bits. -/
theorem recover (r : Restrictions x u v U V) : fill x v (trim x v V) = V := by
  have width := r.width
  have fit := fits_select (fun z => z x < v x) r.fitV
  have frontFit := fits_select (fun z => z x = 0) fit
  apply MvPolynomial.ext
  intro z
  rw [fill,coeff_add]
  by_cases hz : z ≤ v
  · have bound := hz x
    rw [coeff_rev frontFit hz,coeff_select,coeff_select,coeff_select]
    by_cases last : z x = v x
    · have low : (v-z) x = 0 := by rw [Finsupp.tsub_apply,last,Nat.sub_self]
      rw [if_neg (by omega : ¬ z x < v x), if_pos low, if_pos (by omega : (v-z) x < v x),
        zero_add,r.last z hz last]
    · have high : (v-z) x ≠ 0 := by rw [Finsupp.tsub_apply]; omega
      rw [if_pos (by omega : z x < v x), if_neg high,add_zero]
  · rw [fit.zero hz,(fits_rev _ _).zero hz,r.fitV.zero hz,add_zero]

def assigned (x : ι) (v : Index ι) : Finset (Index ι) :=
  (indices v).filter fun z => z x < v x

def pairs (x : ι) (u v : Index ι) : Finset (Poly ι Bit × Poly ι Bit) :=
  ((indices u).powerset ×ˢ (assigned x v).powerset).image fun z =>
    (form z.1,fill x v (form z.2))

theorem mem_pairs (r : Restrictions x u v U V) : (U,V) ∈ pairs x u v := by
  rw [pairs,mem_image]
  refine ⟨(U.support,(trim x v V).support),mem_product.mpr
    ⟨mem_powerset.mpr ?_,mem_powerset.mpr ?_⟩,?_⟩
  · exact fun z hz => mem_indices.mpr (r.fitU.bound hz)
  · intro z hz
    change z ∈ (trim x v V).support at hz
    rw [mem_support_iff,trim,coeff_select] at hz
    split at hz
    · exact mem_filter.mpr ⟨mem_indices.mpr (r.fitV.bound (mem_support_iff.mpr hz)),by assumption⟩
    · contradiction
  · simp only [form_support,recover r]

theorem pair_bound (x : ι) (u v : Index ι) :
    (pairs x u v).card ≤ 2^((indices u).card+(assigned x v).card) := by
  apply card_image_le.trans
  rw [card_product,card_powerset,card_powerset,pow_add]

def products (v : Index ι) (z : Poly ι Bit × Poly ι Bit) :=
  (z.1*z.2,z.1*rev v z.2)

def decode (w : Point ι) (P : Poly ι Bit) : Routing.Mask ι :=
  (box w).filter fun p => coeff (index p) P = 1

theorem decode_code {w : Point ι} {A : Routing.Mask ι} (h : A ⊆ box w) :
    decode w (code Bit A) = A := by
  ext p
  rw [decode,mem_filter]
  by_cases hp : p ∈ box w
  · simp [hp,coeff_code Bit h,site_index hp]
  · exact iff_of_false (fun hx => hp hx.1) (fun hx => hp (h hx))

def outputs (x : ι) (w : Point ι) : Finset (Routing.Mask ι × Routing.Mask ι) :=
  ((indices (cap w)).filter (fun v => 2 ≤ v x)).biUnion (fun v =>
    (pairs x (cap w-v) v).image fun z =>
      (decode w (products v z).1,decode w (products v z).2))

/-- The unpruned finite factor search contains every feasible input.
Integer lag and graph checks are separate acceptance conditions. -/
theorem covered {w : Point ι} {A B : Routing.Mask ι} (h : Problem x w A B) :
    (A,B) ∈ outputs x w := by
  obtain ⟨u,v,U,V,_,_,_,_,_,f,r⟩ := signed_and_parity h
  have le : v ≤ cap w := by
    rw [← f.split]
    exact le_add_self
  have e : cap w - v = u := by
    rw [← f.split]
    ext i
    rw [Finsupp.tsub_apply,Finsupp.add_apply,Nat.add_sub_cancel]
  refine mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_indices.mpr le,r.width⟩,?_⟩
  rw [e,mem_image]
  refine ⟨(parity U,parity V),mem_pairs r,?_⟩
  simp only [products,← f.first,← f.second,decode_code h.insideA,decode_code h.insideB]

end Diffraction.Enumeration
