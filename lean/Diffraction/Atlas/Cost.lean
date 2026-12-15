import Diffraction.Atlas.Paid

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! A successful addition test is equivalent to an admissible set of
the stated maximum cardinality. For slices this holds for the restricted
relation whose paths keep their entire transverse coordinate fixed. -/

variable {s : Shape} {m k : ℕ} {r : Rule}

theorem pos_ok (h : positive s = true) : ∀ i, 0 < dims s i := by
  rw [positive,decide_eq_true_eq] at h
  intro i
  rcases Grid.axes i with rfl|rfl|rfl <;> simp only [dims,xyz_x,xyz_y,xyz_z] <;> omega

def Budget (s : Shape) (r : Rule) (A : Routing.Mask Axis) (k : ℕ) :=
  ∃ E ⊆ box (dims s), E.card ≤ k ∧ Cross 0 (Arc r) (dims s) (A ∪ E)

def ExactCost (s : Shape) (r : Rule) (A : Routing.Mask Axis) (k : ℕ) :=
  Budget s r A k ∧ ∀ j < k, ¬ Budget s r A j

theorem Budget.monotone {A : Routing.Mask Axis} {j : ℕ}
    (h : Budget s r A j) (le : j ≤ k) : Budget s r A k := by
  obtain ⟨e,a,b,c⟩ := h
  exact ⟨e,a,b.trans le,c⟩

theorem budget_zero {A : Routing.Mask Axis} :
    Budget s r A 0 ↔ Cross 0 (Arc r) (dims s) A := by
  constructor
  · rintro ⟨e,_,n,h⟩
    rwa [card_eq_zero.mp (Nat.eq_zero_of_le_zero n),union_empty] at h
  exact fun h => ⟨∅,empty_subset _,le_rfl,by simpa⟩

theorem budget_gap (pos : positive s = true) {A : Routing.Mask Axis} (ha : A ⊆ box (dims s))
    (step : ∀ {p q}, Face p q → Arc r p q) :
    Budget s r A k ↔ gap 0 (Arc r) (dims s) A ≤ k := by
  constructor
  · rintro ⟨E,he,n,c⟩
    have h : ConnectedWith 0 (Arc r) (dims s) (free Axis) A (E \ A).card := by
      rw [ConnectedWith,scope_free,inter_eq_left.mpr ha]
      refine ⟨E \ A,sdiff_subset_sdiff he (Subset.refl _),rfl,enlarge c ?_⟩
      intro q hq
      by_cases e : q ∈ A
      · exact mem_union_left _ e
      exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp hq).resolve_left e,e⟩)
    exact h.lower.trans ((card_le_card sdiff_subset).trans n)
  intro h
  have ok : Valid 0 (dims s) (free Axis) := ⟨pos_ok pos,rfl,fun _ _ e => by cases e⟩
  have path := gapIn_spec ok A step
  rw [ConnectedWith,scope_free,inter_eq_left.mpr ha] at path
  obtain ⟨E,he,n,c⟩ := path
  exact ⟨E,he.trans sdiff_subset,n.le.trans h,c⟩

theorem exact_cost (ok : graphs s = true) (existsAt : can s r m k = true)
    (stop : k = 0 ∨ can s r m (k-1) = false) : ExactCost s r (pixels s m) k := by
  refine ⟨(can_iff ok).mp existsAt,?_⟩
  intro j hj h
  have e := (can_iff (k:=k-1) ok).mpr (h.monotone (by omega))
  rcases stop with eq|eq
  · omega
  · rw [eq] at e; contradiction

theorem ExactCost.gap_eq {A : Routing.Mask Axis} (h : ExactCost s r A k)
    (pos : positive s = true) (ha : A ⊆ box (dims s))
    (step : ∀ {p q}, Face p q → Arc r p q) :
    gap 0 (Arc r) (dims s) A = k := by
  apply le_antisymm ((budget_gap pos ha step).mp h.1)
  by_contra! less
  exact h.2 _ less ((budget_gap pos ha step).mpr le_rfl)

theorem slice_walk {a : Axis} {A : Routing.Mask Axis} {p : Point Axis}
    (h : Reach 0 (fun u v => Face u v ∧ u a = v a) A p) :
    Reach 0 Face (A.filter (fun q => q a = p a)) p := by
  induction h with
  | start hp hx => exact .start (mem_filter.mpr ⟨hp,rfl⟩) hx
  | next _ hq e ih =>
    rw [e.2] at ih
    exact .next ih (mem_filter.mpr ⟨hq,rfl⟩) e.1

theorem slice_iff (a : Axis) (A : Routing.Mask Axis) :
    Cross 0 (fun u v => Face u v ∧ u a = v a) (dims s) A ↔
      ∃ z, Cross 0 Face (dims s) (A.filter (fun q => q a = z)) := by
  constructor
  · rintro ⟨p,h,e⟩
    exact ⟨_,p,slice_walk h,e⟩
  rintro ⟨z,p,h,e⟩
  refine ⟨p,?_,e⟩
  clear e
  induction h with
  | start hp hx => exact .start (mem_filter.mp hp).1 hx
  | next old hq e ih =>
    exact .next ih (mem_filter.mp hq).1 ⟨e,
      (mem_filter.mp old.mem).2.trans (mem_filter.mp hq).2.symm⟩

end Diffraction.Atlas
