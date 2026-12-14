import Diffraction.Enumeration.Encoding

/-! Flat-factor jobs. Corresponding sections have the same integer
autocorrelation and population. Every nonempty pair gives the same nonunit
positive quotient at any radix at least two. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Finset MvPolynomial Routing
variable {ι : Type*} {d u v a : Index ι} {P Q U V : Poly ι ℤ}
  {x : ι} {s : Finset ι} {b : ℤ} {order : List ι}

theorem Factors.sections (h : Factors d P Q u v U V) (flat : Flat s v) (a : Index ι) :
    Factors d (slice s a P) (slice s a Q) u v (slice s a U) V := by
  refine ⟨h.split,fits_select _ h.fitU,h.fitV,?_,?_⟩
  · rw [h.first,slice_mul flat h.fitV]
  · rw [h.second,slice_mul flat (fits_rev v V)]

theorem Factors.other_orientation (h : Factors d P Q u v U V) :
    Factors d P (rev d Q) v u V U := by
  refine ⟨(add_comm _ _).trans h.split,h.fitV,h.fitU,h.first.trans (mul_comm _ _),
    h.flipped.1.trans (mul_comm _ _)⟩

theorem Factors.equal_corr (h : Factors d P Q u v U V) :
    P * rev d P = Q * rev d Q := by
  rw [h.flipped.1,h.flipped.2,h.first,h.second]
  ring

theorem Factors.equal_count (h : Factors d P Q u v U V) : ones P = ones Q := by
  rw [h.first,h.second,map_mul,map_mul,ones_rev]

theorem Factors.empty_iff (h : Factors d P Q u v U V) : P = 0 ↔ Q = 0 := by
  have e : V = 0 ↔ rev v V = 0 :=
    ⟨fun e => by rw [e,map_zero],fun e => by rw [← rev_rev h.fitV,e,map_zero]⟩
  rw [h.first,h.second,mul_eq_zero,mul_eq_zero,e]

private theorem Factors.both_fit (h : Factors d P Q u v U V) : Fits d P ∧ Fits d Q := by
  rw [h.first,h.second,← h.split]
  exact ⟨h.fitU.mul h.fitV,h.fitU.mul (fits_rev v V)⟩

private theorem Factors.vary (h : Factors d P Q u v U V) (flat : Flat s v)
    (p : binary P) (q : binary Q) (ne : P ≠ Q) (hb : 2 ≤ b)
    (all : ∀ i, i ∈ order ∨ i ∈ s) :
    radix b d order V ≠ radix b d order (rev v V) := by
  intro eq
  apply ne
  apply MvPolynomial.ext
  intro z
  have pair := h.sections flat z
  have same : radix b d order (slice s z P) = radix b d order (slice s z Q) := by
    rw [pair.first,pair.second,map_mul,map_mul,eq]
  have ident := section_injective hb all (binary_select p _) (binary_select q _)
    pair.both_fit.1 pair.both_fit.2 (section_slice P s z) (section_slice Q s z) same
  have self : On s z z := fun _ _ => rfl
  have e := congrArg (coeff z) ident
  rw [coeff_select,coeff_select,if_pos self,if_pos self] at e
  exact e

/-- Grouping by reduced fractions is equivalent to the displayed
cross-product identity with fixed positive numerator and denominator. -/
structure Grouped (d : Index ι) (s : Finset ι) (P Q : Poly ι ℤ) : Prop where
  both_empty : ∀ a, slice s a P = 0 ↔ slice s a Q = 0
  populations : ∀ a, ones (slice s a P) = ones (slice s a Q)
  correlations : ∀ a, slice s a P * rev d (slice s a P) =
    slice s a Q * rev d (slice s a Q)
  ratios : ∀ b : ℤ, 2 ≤ b → ∀ order : List ι, (∀ i, i ∈ order ∨ i ∈ s) →
    ∃ α β : ℤ, 0 < α ∧ 0 < β ∧ α ≠ β ∧ ∀ a, slice s a P ≠ 0 →
      0 < radix b d order (slice s a P) ∧ 0 < radix b d order (slice s a Q) ∧
      radix b d order (slice s a P) * β = radix b d order (slice s a Q) * α

theorem Factors.grouped (h : Factors d P Q u v U V) (flat : Flat s v)
    (p : binary P) (q : binary Q) (ne : P ≠ Q) : Grouped d s P Q := by
  refine ⟨fun a => (h.sections flat a).empty_iff,
    fun a => (h.sections flat a).equal_count,fun a => (h.sections flat a).equal_corr,?_⟩
  intro b hb l all
  have np : P ≠ 0 := fun e => ne (e.trans (h.empty_iff.mp e).symm)
  have nq := mt h.empty_iff.mpr np
  have posP := radix_positive hb p np d l
  have posQ := radix_positive hb q nq d l
  refine ⟨_,_,posP,posQ,?_,?_⟩
  · rw [h.first,map_mul] at posP
    rw [h.first,h.second,map_mul,map_mul]
    exact fun eq => h.vary flat p q ne hb all
      (mul_left_cancel₀ (left_ne_zero_of_mul posP.ne') eq)
  · intro a na
    have pair := h.sections flat a
    have nb := mt pair.empty_iff.mpr na
    refine ⟨radix_positive hb (binary_select p _) na d l,
      radix_positive hb (binary_select q _) nb d l,?_⟩
    rw [pair.first,pair.second,h.first,h.second,map_mul,map_mul,map_mul,map_mul]
    ac_rfl

/-- A nonzero polynomial attains its coordinatewise degree. -/
theorem attained (ne : P ≠ 0) (i : ι) : Touch P i (degreeOf i P) := by
  obtain ⟨z,hz,best⟩ := exists_max_image P.support (fun z => z i) (support_nonempty.mpr ne)
  exact ⟨z,hz,le_antisymm (le_degreeOf_of_mem_support i hz) (degreeOf_le_iff.mpr best)⟩

def Extremes (P : Poly ι ℤ) (i : ι) (lo hi : ℕ) : Prop :=
  Touch P i lo ∧ Touch P i hi ∧ ∀ a ∈ P.support, lo ≤ a i ∧ a i ≤ hi

theorem extremes_of_reverse (fit : Fits d P) (ne : P ≠ 0) (i : ι) :
    Extremes P i (d i-degreeOf i (rev d P)) (degreeOf i P) := by
  refine ⟨(attained (rev_ne_zero fit ne) i).reflect fit,attained ne i,?_⟩
  intro z hz
  have hr : d-z ∈ (rev d P).support := by
    rw [mem_support_iff,coeff_rev fit (sub_bound _ _),twice_sub (fit.bound hz)]
    exact mem_support_iff.mp hz
  have bound := le_degreeOf_of_mem_support i hr
  rw [Finsupp.tsub_apply] at bound
  exact ⟨by omega,le_degreeOf_of_mem_support i hz⟩

private theorem full_degree (fit : Fits d P) (h : Touch P x (d x)) :
    degreeOf x P = d x := by
  obtain ⟨z,hz,h⟩ := h
  exact le_antisymm (fit x) (h ▸ le_degreeOf_of_mem_support x hz)

/-- Equal end positions are valid for lines when the varying factor
touches both end faces on that axis. -/
theorem Factors.endpoints (h : Factors d P Q u v U V)
    (edges : Touch V x 0 ∧ Touch V x (v x)) (np : P ≠ 0) :
    ∃ lo hi, Extremes P x lo hi ∧ Extremes Q x lo hi := by
  have nq := mt h.empty_iff.mpr np
  have nu := left_ne_zero_of_mul (show U*V ≠ 0 by rwa [← h.first])
  have nv := right_ne_zero_of_mul (show U*V ≠ 0 by rwa [← h.first])
  have nU := rev_ne_zero h.fitU nu
  have nV := rev_ne_zero h.fitV nv
  have flip : Touch (rev v V) x (v x) := by
    have zero : Touch (rev v (rev v V)) x 0 := by rw [rev_rev h.fitV]; exact edges.1
    simpa using zero.reflect (fits_rev v V)
  have deg : degreeOf x P = degreeOf x Q := by
    rw [h.first,h.second,degree_product x nu nv,degree_product x nu nV,
      full_degree h.fitV edges.2, full_degree (fits_rev v V) flip]
  have reversed : degreeOf x (rev d P) = degreeOf x (rev d Q) := by
    rw [h.flipped.1,h.flipped.2,degree_product x nU nV,degree_product x nU nv,
      full_degree h.fitV edges.2, full_degree (fits_rev v V) flip]
  refine ⟨_,_,extremes_of_reverse h.both_fit.1 np x,?_⟩
  rw [deg,reversed]
  exact extremes_of_reverse h.both_fit.2 nq x

variable [Fintype ι] [DecidableEq ι] {A B : Routing.Mask ι} {w : Point ι}

theorem Problem.section_jobs (h : Problem x w A B)
    (f : Factors (cap w) (code ℤ A) (code ℤ B) u v U V) :
    (∀ s, Flat s v → Grouped (cap w) s (code ℤ A) (code ℤ B)) ∧
    (∀ s, Flat s u → Grouped (cap w) s (code ℤ A) (code ℤ (inverted w B))) := by
  refine ⟨fun _ flat => f.grouped flat (binary_code h.insideA) (binary_code h.insideB)
    (h.different ℤ),?_⟩
  intro s flat
  have ne : code ℤ A ≠ code ℤ (inverted w B) := by
    intro eq
    rw [code_inverted _ h.insideB] at eq
    exact h.not_inverted ℤ (by rw [eq,rev_rev (fits_code _ h.insideB)])
  have other := f.other_orientation
  rw [← code_inverted _ h.insideB] at other
  exact other.grouped flat (binary_code h.insideA) (binary_code (inverted_inside h.insideB)) ne

end Diffraction.Enumeration
