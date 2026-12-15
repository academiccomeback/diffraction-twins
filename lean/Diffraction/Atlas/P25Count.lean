import Diffraction.Atlas.P25Blocks

/-! The block recurrence is an exact cardinality identity. Its two
branches are disjoint, and removing the newly decided block gives an
inverse on each branch. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas.P25
open Finset Routing Enumeration Enumeration.Manifest Enumeration.Grid
variable {s : Shape} {a b i j g : ℕ} {xs : List ℕ}

def branch (s : Shape) (a b : ℕ) (xs : List ℕ) (i j g : ℕ) (p : Bool) :=
  (fun A => fill s g p ∪ A) '' remaining s a b xs i j g p

theorem branches (dis : Disjoint (pixels s g) (panel s xs)) :
    family s a b (g :: xs) i j =
      branch s a b xs i j g false ∪ branch s a b xs i j g true := by
  ext A
  have lift (p : Bool) (h : A ∈ branch s a b xs i j g p) : A ∈ family s a b (g :: xs) i j := by
    obtain ⟨R,some,e⟩ := h
    obtain ⟨free,first,second⟩ := remaining_iff.mp some
    rw [← e]
    exact ⟨assemble dis free p,by rwa [charge dis free.1],by rwa [charge dis free.1]⟩
  refine ⟨?_,fun h => h.elim (lift false) (lift true)⟩
  rintro ⟨free,first,second⟩
  obtain ⟨rest,p,e⟩ := separate free
  let R := A ∩ panel s xs
  have found : A ∈ branch s a b xs i j g p := by
    refine ⟨R,remaining_iff.mpr ⟨rest,?_,?_⟩,e.symm⟩
    · rw [← charge dis rest.1 p a,← e]
      exact first
    · rw [← charge dis rest.1 p b,← e]
      exact second
  cases p
  · exact .inl found
  · exact .inr found

theorem branches_disjoint (ne : (pixels s g).Nonempty)
    (dis : Disjoint (pixels s g) (panel s xs)) :
    Disjoint (branch s a b xs i j g false) (branch s a b xs i j g true) := by
  apply Set.disjoint_left.mpr
  rintro A ⟨X,hx,ex⟩ ⟨Y,_,ey⟩
  obtain ⟨p,hp⟩ := ne
  have h : p ∈ A := by rw [← ey]; exact mem_union_left _ hp
  rw [← ex] at h
  have m := (remaining_iff.mp hx).1.1 (by simpa [fill] using h : p ∈ X)
  exact disjoint_left.mp dis hp m

theorem resume_eq (f : ℕ → ℕ → ℕ) (u v : ℕ) : resume f u v = f u v := by
  cases u <;> cases v <;> rfl

theorem branch_card (dis : Disjoint (pixels s g) (panel s xs))
    (ih : ∀ i j, (family s a b xs i j).ncard = ways s a b xs i j) (p : Bool) :
    (branch s a b xs i j g p).ncard =
      spend (ways s a b xs) i j (fee s a g p) (fee s b g p) := by
  have inj : Set.InjOn (fun A => fill s g p ∪ A) (remaining s a b xs i j g p) := by
    intro A ha B hb eq
    have h := congrArg (fun C : Routing.Mask Axis => C ∩ panel s xs) eq
    exact (undo dis (remaining_iff.mp ha).1.1 p).symm.trans
      (h.trans (undo dis (remaining_iff.mp hb).1.1 p))
  rw [branch,inj.ncard_image]
  simp only [remaining,spend,resume_eq]
  split
  · exact ih _ _
  · exact Set.ncard_empty _

theorem family_card (good : legal s xs = true) (a b i j : ℕ) :
    (family s a b xs i j).ncard = ways s a b xs i j := by
  induction xs generalizing i j with
  | nil =>
    have empty : panel s [] = ∅ := by ext q; simp [panel,joined,mem_pixels]
    have singleton : family s a b [] i j = {∅} := by
      ext A
      constructor
      · rintro ⟨⟨sub,_⟩,_⟩
        rw [empty] at sub
        exact Set.mem_singleton_iff.mpr (Subset.antisymm sub (empty_subset _))
      rintro rfl
      simp [family,Free,costAt,empty,distance]
    rw [singleton,Set.ncard_singleton,ways]
  | cons g xs ih =>
    obtain ⟨ne,dis,tail⟩ := block_legal good
    have fin (p : Bool) : (branch s a b xs i j g p).Finite :=
      (remaining_finite _ _ _ _ _ _ _ _).image _
    rw [branches dis,Set.ncard_union_eq (branches_disjoint ne dis) (fin _) (fin _),
      branch_card dis (ih tail),branch_card dis (ih tail),ways]

end Diffraction.Atlas.P25
