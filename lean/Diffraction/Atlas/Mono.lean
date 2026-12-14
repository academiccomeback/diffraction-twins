import Diffraction.Enumeration.Geometry

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing


/-! Equivalence of the single-site electrical tests and the minimum
edit distances. Ordered lags may also be counted by looking at each
site in the box once. -/
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι}
  {w : Point ι} {A B : Routing.Mask ι} {step : Point ι → Point ι → Prop}

omit [DecidableEq ι] [Fintype ι] in
theorem enlarge (hc : Cross x step w A) (hs : A ⊆ B) : Cross x step w B := by
  obtain ⟨p,hp,e⟩ := hc
  exact ⟨p,hp.mono hs,e⟩

theorem cover_one (h : ∀ i, 0 < w i) (ha : A ⊆ box w) (e : A.card < 2) :
    ∃ p ∈ box w, A ⊆ {p} := by
  by_cases a : A.Nonempty
  · obtain ⟨p,hp⟩ := a
    exact ⟨p,ha hp,fun q hq => mem_singleton.mpr (card_le_one.mp (show A.card ≤ 1 by omega) q hq p hp)⟩
  rw [not_nonempty_iff_eq_empty.mp a]
  exact ⟨0,mem_box.mpr (fun i => ⟨le_rfl,h i⟩),empty_subset _⟩

theorem wire_iff (h : ∀ i, 0 < w i) (ha : A ⊆ box w) :
    2 ≤ wire x w A ↔ ∀ p ∈ box w, Cross x Face w (A.erase p) := by
  constructor
  · intro e p _
    by_cases b : p ∈ A
    · by_contra f
      have t := wire_le (singleton_subset_iff.mpr b) (show ¬ Cross x Face w (A \ {p}) by
        rwa [sdiff_singleton_eq_erase])
      rw [card_singleton] at t
      omega
    rw [erase_eq_of_notMem b]
    exact Enumeration.wire_live (by omega)
  intro e
  obtain ⟨E,he,ne,b⟩ := wire_spec x w A
  by_contra! small
  obtain ⟨p,hp,sub⟩ := cover_one h (he.trans ha) (by omega)
  apply b (enlarge (e p hp) ?_)
  intro q hq
  exact mem_sdiff.mpr ⟨(mem_erase.mp hq).2,
    fun m => (mem_erase.mp hq).1 (mem_singleton.mp (sub m))⟩

theorem add_iff (h : ∀ i, 0 < w i) (hb : B ⊆ box w)
    (admits : ∀ {p q}, Face p q → step p q) :
    2 ≤ gap x step w B ↔ ∀ p ∈ box w, ¬ Cross x step w (insert p B) := by
  constructor
  · intro e p hp cross
    let E : Routing.Mask ι := {p} \ B
    have path : ConnectedWith x step w (free ι) B E.card := by
      rw [ConnectedWith,scope_free,inter_eq_left.mpr hb]
      refine ⟨E,sdiff_subset_sdiff (singleton_subset_iff.mpr hp) (Subset.refl _),rfl,
        enlarge cross ?_⟩
      intro q hq
      by_cases occ : q ∈ B
      · exact mem_union_left _ occ
      exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_singleton.mpr ((mem_insert.mp hq).resolve_right occ),occ⟩)
    have card : E.card ≤ 1 := (card_le_card sdiff_subset).trans (card_singleton p).le
    exact (by decide : ¬ 2 ≤ (1:ℕ)) (e.trans (path.lower.trans card))
  intro e
  have ok : Valid x w (free ι) := ⟨h,rfl,fun _ _ z => by cases z⟩
  have path := gapIn_spec ok B admits
  rw [ConnectedWith,scope_free,inter_eq_left.mpr hb] at path
  obtain ⟨E,he,ne,cross⟩ := path
  by_contra! small
  unfold gap at small
  obtain ⟨p,hp,sub⟩ := cover_one h (he.trans sdiff_subset) (by omega)
  refine e p hp (enlarge cross ?_)
  intro q hq
  exact mem_insert.mpr ((mem_union.mp hq).elim Or.inr (fun m => .inl (mem_singleton.mp (sub m))))

theorem gap_iff (h : ∀ i, 0 < w i) (hb : B ⊆ box w) :
    2 ≤ gap x Face w B ↔ ∀ p ∈ box w, ¬ Cross x Face w (insert p B) :=
  add_iff h hb fun e => e

theorem lag_sum (ha : A ⊆ box w) (d : Point ι) :
    correlation A d = ∑ p ∈ box w, if p ∈ A ∧ p+d ∈ A then 1 else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,correlation]
  apply card_bij' (fun z _ => z.2) (fun p _ => (p+d,p))
  · intro z hz
    obtain ⟨m,h⟩ := mem_filter.mp hz
    obtain ⟨u,v⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨ha v,v,by rwa [h,add_sub_cancel]⟩
  · intro p hp
    obtain ⟨_,a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,by rw [add_sub_cancel_left]⟩
  · intro z hz
    rw [(mem_filter.mp hz).2,add_sub_cancel]
  · exact fun _ _ => rfl

end Diffraction.Atlas
