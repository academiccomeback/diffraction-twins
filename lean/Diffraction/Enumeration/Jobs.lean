import Diffraction.Enumeration.Finite

/-! The univariate and multifactor jobs cover the search. The argument
uses the parity factors, whose extreme slices have already been verified. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Finset MvPolynomial
variable {ι : Type*} {x i : ι} {u v a : Index ι} {U V : Poly ι Bit}

def Along (i : ι) (u : Index ι) : Prop := ∀ j, j ≠ i → u j = 0

theorem Along.eq (h : Along i u) {b : Index ι} (ha : a ≤ u) (hb : b ≤ u)
    (e : a i = b i) : a = b := by
  ext j
  by_cases he : j = i
  · exact he.symm ▸ e
  · have := h j he
    have := ha j
    have := hb j
    omega

private theorem edge_bit (h : Along i u) (fit : Fits u U) (ha : a ≤ u)
    (touch : Touch U i (a i)) : coeff a U = 1 := by
  obtain ⟨b,hb,e⟩ := touch
  rw [← h.eq (fit.bound hb) ha e]
  exact bit_one (mem_support_iff.mp hb)

/-- A binary factor supported on a line of at most three cells, with
both ends present, is a palindrome. -/
theorem short_palindrome (h : Along i u) (fit : Fits u U)
    (ends : Touch U i 0 ∧ Touch U i (u i)) (small : u i ≤ 2) : U = rev u U := by
  apply MvPolynomial.ext
  intro z
  by_cases hz : z ≤ u
  · rw [coeff_rev fit hz]
    have hsub := sub_bound u z
    have := hz i
    have flip := Finsupp.tsub_apply u z i
    by_cases middle : z i = (u-z) i
    · exact congrArg (fun a => coeff a U) (h.eq hz hsub middle)
    have touch (b : Index ι) (e : b i = 0 ∨ b i = u i) : Touch U i (b i) := by
      rcases e with low | high
      · rw [low]; exact ends.1
      · rw [high]; exact ends.2
    rw [edge_bit h fit hz (touch z (by omega)),
        edge_bit h fit hsub (touch (u-z) (by omega))]
  · rw [fit.zero hz,(fits_rev _ _).zero hz]

theorem Restrictions.longU (r : Restrictions x u v U V) (h : Along i u) : 3 ≤ u i := by
  by_contra! short
  exact r.differentU (short_palindrome h r.fitU (r.tightU i) (by omega))

theorem Restrictions.longV (r : Restrictions x u v U V) (h : Along i v) :
    i = x ∧ 3 ≤ v x := by
  have e : i = x := by
    by_contra ne
    have := h x (Ne.symm ne)
    have := r.width
    omega
  subst i
  refine ⟨rfl,?_⟩
  by_contra! short
  exact r.differentV (short_palindrome h r.fitV r.endsV (by omega))

theorem thin_or_many (u : Index ι) (x : ι) :
    (∃ i, Along i u) ∨ 2 ≤ u.support.card := by
  by_cases many : 2 ≤ u.support.card
  · exact .inr many
  left
  have few : u.support.card ≤ 1 := by omega
  rcases u.support.eq_empty_or_nonempty with empty | ⟨i,hi⟩
  · exact ⟨x,fun j _ => Finsupp.notMem_support_iff.mp (by simp [empty])⟩
  · refine ⟨i,fun j hj => Finsupp.notMem_support_iff.mp ?_⟩
    exact fun h => hj (card_le_one.mp few j h i hi)

theorem Restrictions.job (r : Restrictions x u v U V) :
    (∃ i, Along i u ∧ 3 ≤ u i) ∨ (Along x v ∧ 3 ≤ v x) ∨
    (2 ≤ u.support.card ∧ 2 ≤ v.support.card) := by
  rcases thin_or_many u x with ⟨i,h⟩ | many
  · exact .inl ⟨i,h,r.longU h⟩
  right
  rcases thin_or_many v x with ⟨i,h⟩ | more
  · obtain ⟨rfl,long⟩ := r.longV h
    exact .inl ⟨h,long⟩
  · exact .inr ⟨many,more⟩

theorem Along.flat [Fintype ι] [DecidableEq ι] (h : Along i u) : Flat (univ.erase i) u :=
  fun j hj => h j (mem_erase.mp hj).1

theorem depth_two {d : Index ι} (e : u+v = d) (thin : d i = 1) : u i = 0 ∨ v i = 0 := by
  have := DFunLike.congr_fun e i
  rw [Finsupp.add_apply] at this
  omega

end Diffraction.Enumeration
