import Diffraction.Enumeration.Coverage

/-! The line and section tests in the two independent programs.

The common grouping key is a reduced rational. Equality of endpoint
positions is proved only for the line jobs where the varying factor
touches both ends. The group tests for planar sections do not require
equal first positions in a serialized section. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Finset MvPolynomial Routing

variable {ι : Type*} {d u v : Index ι} {P Q U V : Poly ι ℤ}
  {x i : ι} {s : Finset ι} {b : ℤ} {order : List ι}

private theorem reduced_positive {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    0 < (Rat.divInt a b).num := by
  let r := Rat.divInt a b
  have eq : Rat.divInt a b = ⟨r.num,r.den,r.den_nz,r.reduced⟩ := rfl
  obtain ⟨m,_,num,den⟩ := Rat.divInt_num_den hb.ne' eq
  have pos : 0 < m := by
    by_contra! np
    rw [den] at hb
    exact hb.not_ge (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) np)
  change 0 < r.num
  by_contra! np
  rw [num] at ha
  exact ha.not_ge (mul_nonpos_of_nonpos_of_nonneg np pos.le)

structure Keyed (d : Index ι) (s : Finset ι) (P Q : Poly ι ℤ)
    (b : ℤ) (order : List ι) (r : Rat) : Prop where
  numerator : 0 < r.num
  denominator : 0 < r.den
  primitive : Nat.Coprime r.num.natAbs r.den
  nonunit : r ≠ 1
  key : ∀ a, slice s a P ≠ 0 →
    0 < radix b d order (slice s a P) ∧ 0 < radix b d order (slice s a Q) ∧
    Rat.divInt (radix b d order (slice s a P)) (radix b d order (slice s a Q)) = r

theorem Grouped.reduced (h : Grouped d s P Q) (hb : 2 ≤ b)
    (all : ∀ j, j ∈ order ∨ j ∈ s) : ∃ r, Keyed d s P Q b order r := by
  obtain ⟨α,β,ha,hb,ne,key⟩ := h.ratios b hb order all
  let r := Rat.divInt α β
  refine ⟨r,reduced_positive ha hb,r.den_pos,r.reduced,?_,?_⟩
  · intro one
    have e := one.trans (Rat.divInt_self' hb.ne').symm
    exact ne (mul_right_cancel₀ hb.ne' ((Rat.divInt_eq_divInt_iff hb.ne' hb.ne').mp e))
  intro a na
  obtain ⟨pos,den,eq⟩ := key a na
  exact ⟨pos,den,(Rat.divInt_eq_divInt_iff den.ne' hb.ne').mpr (eq.trans (mul_comm _ _))⟩

theorem radix_line (d : Index ι) (i : ι) (b : ℤ) (hp : binary P) :
    radix b d [i] P = ∑ z ∈ P.support, b^(z i) := by
  simp [radix_sum hp,serial]

/-- All the arithmetic tests for one common axis, including the end
indices for every nonempty line and both implementations' keys. -/
structure LineJob [Fintype ι] [DecidableEq ι] (d : Index ι) (i : ι)
    (P Q : Poly ι ℤ) : Prop where
  groups : Grouped d (univ.erase i) P Q
  endpoints : ∀ a, slice (univ.erase i) a P ≠ 0 → ∃ lo hi,
    Extremes (slice (univ.erase i) a P) i lo hi ∧ Extremes (slice (univ.erase i) a Q) i lo hi
  keys : ∀ b : ℤ, 2 ≤ b → ∃ r, Keyed d (univ.erase i) P Q b [i] r

variable [Fintype ι] [DecidableEq ι] {w : Point ι} {A B : Routing.Mask ι}

theorem Factors.lines (f : Factors d P Q u v U V) (h : Along i v)
    (ends : Touch V i 0 ∧ Touch V i (v i)) (g : Grouped d (univ.erase i) P Q) :
    LineJob d i P Q := by
  refine ⟨g,fun a ne => (f.sections h.flat a).endpoints ends ne,
    fun _ hb => g.reduced hb ?_⟩
  intro j
  by_cases e : j = i
  · exact .inl (by simp [e])
  · exact .inr (mem_erase.mpr ⟨e,mem_univ _⟩)

theorem Problem.lines (h : Problem x w A B)
    (f : Factors (cap w) (code ℤ A) (code ℤ B) u v U V) :
    (∀ i, Along i v → i = x ∧ LineJob (cap w) i (code ℤ A) (code ℤ B)) ∧
    (∀ i, Along i u → LineJob (cap w) i (code ℤ A) (code ℤ (inverted w B))) := by
  have r := h.restrict f
  have g := h.section_jobs f
  constructor
  · intro i hi
    have eq : i = x := by
      by_contra ne
      have := hi x (Ne.symm ne)
      have := r.width
      omega
    subst i
    exact ⟨rfl,f.lines hi r.endsV (g.1 _ hi.flat)⟩
  intro i hi
  have other := f.other_orientation
  rw [← code_inverted _ h.insideB] at other
  exact other.lines hi (r.tightU i) (g.2 _ hi.flat)

omit [DecidableEq ι] in
/-- Projection preserves the full multiset of signed differences. The
multiplicity of collisions in the projected coordinates is retained. -/
theorem projected_lags {G : Type*} [AddGroup G] (φ : Point ι →+ G)
    (same : Homometric A B) :
    (A ×ˢ A).val.map (fun p => φ p.1 - φ p.2) =
      (B ×ˢ B).val.map (fun p => φ p.1 - φ p.2) := by
  have eq := congrArg (Multiset.map φ) (hom_iff_lags.mp same)
  simpa only [lags,Multiset.map_map,Function.comp_def,map_sub] using eq

theorem Grouped.projections {G : Type*} [AddGroup G] (φ : Point ι →+ G)
    (ha : A ⊆ box w) (hb : B ⊆ box w)
    (g : Grouped (cap w) s (code ℤ A) (code ℤ B)) (a : Index ι) :
    let C := A.filter (fun p => On s a (index p))
    let D := B.filter (fun p => On s a (index p))
    (C ×ˢ C).val.map (fun p => φ p.1 - φ p.2) =
      (D ×ˢ D).val.map (fun p => φ p.1 - φ p.2) :=
  projected_lags φ (g.homometric ha hb a)

end Diffraction.Enumeration
