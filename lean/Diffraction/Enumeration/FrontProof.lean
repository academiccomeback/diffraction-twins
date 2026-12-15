import Diffraction.Enumeration.Screen
import Diffraction.Enumeration.ProductsProof

/-! Checking the nonzero extremes and reversal restrictions before
constructing any complete masks. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Matrix
open Manifest Routing Grid MvPolynomial

variable {u v : Index Axis} {U V : Poly Axis Bit} {f : Table}
  {r i : ℕ} {x : Axis} {idx : ℕ → ℕ} {high : Bool}

def Stores (f : Table) (r : ℕ) (u : Index Axis) (U : Poly Axis Bit) (idx : ℕ → ℕ) : Prop :=
  ∀ ⦃j a : ℕ⦄, j < (lengths u).volume → byKey f.cols (idx j) = some a →
    digit (a.testBit r) = coeff (stamp (lengths u) j) U

theorem stored_pair (row : Row f (witness u v U V) r) (h : Restrictions 0 u v U V) :
    Stores f r u U id ∧ Stores f r v V (second (lengths u) (lengths v)) := by
  constructor
  · intro j a hj e
    rw [byKey_eq,id] at e
    rw [row.read e,witness_first hj]
  · intro j a hj e
    rw [byKey_eq] at e
    rw [row.read e,witness_second h hj]

theorem edge_iff : i ∈ edgeBits (lengths u) x high ↔
    i < (lengths u).volume ∧ stamp (lengths u) i x = (if high then u x else 0) := by
  rw [edgeBits,List.mem_filter,List.mem_range]
  rcases Grid.axes x with rfl | rfl | rfl <;>
    cases high <;> simp [stamp,side,lengths]

theorem Stores.edge (data : Stores f r u U idx) (active : f.live.testBit r = true)
    (hu : Fits u U) (g : Touch U x (if high then u x else 0)) :
    (someBits f idx (edgeBits (lengths u) x high)).testBit r = true := by
  obtain ⟨z,mem,e⟩ := g
  let j := place (lengths u) (coords z)
  have hz : fits (coords z) (lengths u) = true :=
    fits_lengths.mpr (by rw [tag_coords]; exact hu.bound mem)
  have eq : stamp (lengths u) j = z := by unfold j; rw [stamp_place hz,tag_coords]
  have hj : j < (lengths u).volume := place_lt hz
  rw [someBits,unionBits_bit]
  refine ⟨_,List.mem_map.mpr ⟨j,edge_iff.mpr ⟨hj,by rwa [eq]⟩,rfl⟩,?_⟩
  cases d : byKey f.cols (idx j) with
  | none => exact active
  | some c =>
    have m := data hj d
    rw [eq] at m
    change c.testBit r = true
    by_contra! no
    apply mem_support_iff.mp mem
    rw [← m,Bool.eq_false_iff.mpr no]
    rfl

theorem frontiers_pass (row : Row f (witness u v U V) r) (h : Restrictions 0 u v U V) :
    (frontiers f (lengths u) (lengths v)).testBit r = true := by
  obtain ⟨a,b⟩ := stored_pair row h
  rw [frontiers,interBits_bit]
  refine ⟨row.live,?_⟩
  intro q hq
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hq
  simp only [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true]
  refine ⟨⟨a.edge row.live h.fitU (h.tightU x).1,a.edge row.live h.fitU (h.tightU x).2⟩,?_⟩
  by_cases hx : x = 0
  · subst x
    exact .inl (b.edge row.live h.fitV h.endsV.1)
  · rw [if_neg (by simpa using hx : ¬ (x == 0) = true)]
    exact (h.edgesV x).imp (b.edge row.live h.fitV) (b.edge row.live h.fitV)

theorem Stores.ne_rev (data : Stores f r u U idx) (active : f.live.testBit r = true)
    (hu : Fits u U) (ne : U ≠ rev u U) :
    (different f (lengths u) idx).testBit r = true := by
  rw [different,unionBits_bit]
  by_contra! no
  apply ne
  apply MvPolynomial.ext
  intro z
  by_cases hz : z ≤ u
  · let i := place (lengths u) (coords z)
    have inside : fits (coords z) (lengths u) = true :=
      fits_lengths.mpr (by rwa [tag_coords])
    have eq : stamp (lengths u) i = z := by unfold i; rw [stamp_place inside,tag_coords]
    have hi : i < (lengths u).volume := place_lt inside
    specialize no _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    split at no
    · next a b ea eb =>
      have f₁ := data hi ea
      have f₂ := data (flip_lt hi) eb
      rw [stamp_flip hi,eq] at f₂
      rw [eq] at f₁
      rw [coeff_rev hu hz,← f₁,← f₂]
      rw [Nat.testBit_xor] at no
      cases e : a.testBit r <;> cases g : b.testBit r <;> simp [e,g] at no ⊢
    · exact False.elim (by simp [active] at no)
  · rw [hu.zero hz,(fits_rev _ _).zero hz]

theorem orientation_pass (row : Row f (witness u v U V) r) (h : Restrictions 0 u v U V) :
    (orientation f (lengths u) (lengths v)).testBit r = true := by
  obtain ⟨a,b⟩ := stored_pair row h
  rw [orientation,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨a.ne_rev row.live h.fitU h.differentU,b.ne_rev row.live h.fitV h.differentV⟩

end Diffraction.Enumeration.Matrix
