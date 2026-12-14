import Diffraction.Returns.Blocks
import Diffraction.General.Edits

set_option autoImplicit false
noncomputable section
namespace Diffraction.Returns
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! Each leaf gives a finite set of different values of the function
compiled. Bounds propagated by the type of a merge prevent collisions
across leaves. No sorted list or implementation of sorting is trusted. -/

def Values (n lo hi : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card = n ∧ ∀ k ∈ s, lo ≤ k ∧ k < hi ∧ ∃ u, compiled u = k

theorem leaf_sound {n u lo hi : ℕ} (h : go n u lo hi = true) :
    lo ≤ hi ∧ Values n lo hi := by
  induction n generalizing u lo with
  | zero =>
    simp only [go,decide_eq_true_eq] at h
    exact ⟨h, ∅, rfl, by simp⟩
  | succ n ih =>
    simp only [go,Bool.and_eq_true,decide_eq_true_eq] at h
    let k := compiled (u % 33554432)
    have low : lo ≤ k := h.1
    obtain ⟨bound,s,size,above⟩ := ih h.2
    change k+1 ≤ hi at bound
    change ∀ x ∈ s, k+1 ≤ x ∧ _ at above
    have notin : k ∉ s := fun w => (Nat.lt_irrefl _) (above k w).1
    refine ⟨by omega, insert k s, by rw [card_insert_of_notMem notin,size], ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|m
    · exact ⟨low,bound,_,rfl⟩
    obtain ⟨hb,rest⟩ := above x m
    exact ⟨by omega,rest⟩

theorem catalog_sound {n lo hi : ℕ} (h : Catalog n lo hi) : lo ≤ hi ∧ Values n lo hi := by
  induction h with
  | leaf u h => exact leaf_sound h
  | @merge a b lo mid hi _ _ l r =>
    obtain ⟨lm,A,na,ia⟩ := l
    obtain ⟨mh,B,nb,ib⟩ := r
    have dis : Disjoint A B :=
      Finset.disjoint_left.mpr fun k x y => (ia k x).2.1.not_ge (ib k y).1
    refine ⟨lm.trans mh,A ∪ B, by rw [card_union_of_disjoint dis,na,nb],?_⟩
    intro k hk
    rcases mem_union.mp hk with x|y
    · obtain ⟨h1,h2,h3⟩ := ia k x
      exact ⟨h1,h2.trans_le mh,h3⟩
    obtain ⟨h1,h2,h3⟩ := ib k y
    exact ⟨by omega,h2,h3⟩

end Diffraction.Returns
