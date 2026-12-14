import Diffraction.General.Words
import Diffraction.Coding
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Fintype.Option

/-! From sparse multisets of signed terms to the packing estimate. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open Finset Packing

/-- A multiset of prescribed size admits a weakly increasing enumeration. -/
private theorem sorted_enumeration {α : Type*} [LinearOrder α] {m : ℕ}
    (u : Multiset α) (hu : u.card = m) :
    ∃ p : Fin m → α, Monotone p ∧ (List.ofFn p : Multiset α) = u := by
  rw [← hu, ← Multiset.length_sort (s := u) (· ≤ ·)]
  refine ⟨(u.sort (· ≤ ·)).get, (u.pairwise_sort (· ≤ ·)).sortedLE, ?_⟩
  rw [List.ofFn_get, Multiset.sort_eq]

/-- Pad a short multiset with blanks. Decode the sorted address list by
summing the associated terms, giving each blank value zero. -/
private theorem sparse_decoder {m b : ℕ} {A C : Type*} [Fintype A] [AddCommMonoid C]
    (g : A → C) (hsize : Fintype.card A < m*2^b) :
    ∃ decode : Positions m (2^b) → C,
      ∀ l : Multiset A, l.card ≤ m →
        ∃ p, Monotone p ∧ decode p = (l.map g).sum := by
  classical
  have hs : Fintype.card (Option A) ≤ Fintype.card (Fin (m*2^b)) := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact hsize
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
  let g' : Option A → C := fun a => a.elim 0 g
  let d : Fin (m*2^b) → C := Function.extend e g' (fun _ => 0)
  have de : d ∘ e = g' := funext (e.injective.extend_apply g' (fun _ => 0))
  refine ⟨fun p => ((List.ofFn p : Multiset _).map d).sum, ?_⟩
  intro l hl
  let w := l.map some + Multiset.replicate (m-l.card) (none : Option A)
  have hw : (w.map e).card = m := by
    simp only [w, Multiset.card_map, Multiset.card_add, Multiset.card_replicate]
    omega
  obtain ⟨p,hp,he⟩ := sorted_enumeration _ hw
  refine ⟨p,hp,?_⟩
  dsimp only
  rw [he, Multiset.map_map, de]
  change (((l.map some + Multiset.replicate (m-l.card) none).map g').sum) = _
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, show g' none = 0 from rfl, smul_zero, add_zero]
  rfl

/-- Fill the two endpoints after choosing all interior bits freely. -/
theorem end_words (n : ℕ) (bit : Bool) :
    ∃ D : Finset (Word n), 2^(n-2) ≤ D.card ∧ ∀ s ∈ D, Ends s bit := by
  let pad : Word (n-2) → Word n := fun w i =>
    if h : 0 < i.val ∧ i.val + 1 < n then w ⟨i.val-1, by omega⟩ else bit
  have inj : Function.Injective pad := by
    intro u v h
    funext i
    have e := congrFun h (⟨i.val+1, by omega⟩ : Fin n)
    simpa [pad, show i.val+1+1 < n by omega] using e
  refine ⟨univ.image pad, ?_, ?_⟩
  · rw [card_image_of_injective _ inj]
    simp [Word]
  · intro s hs
    obtain ⟨w,_,rfl⟩ := mem_image.mp hs
    intro i hi
    exact dif_neg (by omega)

/-- An obstruction is the sum of at most `m` symbols from a finite
alphabet. If every obstruction admits few words then even with the two
prescribed endpoints one can simultaneously avoid all obstructions. -/
theorem avoid_sparse {n m b : ℕ} {A C : Type*} [Fintype A] [AddCommMonoid C]
    (bit : Bool) (g : A → C) (bad : C → Word n → Prop)
    (hsize : Fintype.card A < m*2^b) (hgap : (b+2)*m+n/2 < n-2)
    (hbound : ∀ c, ∀ S : Finset (Word n), (∀ s ∈ S, bad c s) → S.card ≤ 2^(n/2)) :
    ∃ s : Word n, Ends s bit ∧ ∀ l : Multiset A, l.card ≤ m → ¬ bad (l.map g).sum s := by
  classical
  obtain ⟨decode, hdecode⟩ := sparse_decoder g hsize
  let codes : Finset (Positions m (2^b)) := univ.filter Monotone
  let fiber : Positions m (2^b) → Finset (Word n) := fun p => univ.filter (bad (decode p))
  have countCodes := Packing.count b codes (fun _ hp => (mem_filter.mp hp).2)
  have bound : (codes.biUnion fiber).card ≤ 2^((b+2)*m+n/2) := by
    apply Packing.union_bound _ _ _ _ countCodes
    exact fun p _ => hbound (decode p) (fiber p) (fun _ h => (mem_filter.mp h).2)
  obtain ⟨D,hD,ends⟩ := end_words n bit
  obtain ⟨s,hs,good⟩ := Coding.survivor _ _ hD bound hgap
  refine ⟨s, ends s hs, ?_⟩
  intro l hl h
  obtain ⟨p,hp,eq⟩ := hdecode l hl
  exact good (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,
    mem_filter.mpr ⟨mem_univ _, eq.symm ▸ h⟩⟩)


/-- Uniform bound on the entire failure set. Each failed test can be
encoded by a small multiset. The words in a single fiber need not be
probabilistically independent. -/
theorem sparse_failure {n m b : ℕ} {A C : Type*} [Fintype A] [AddCommMonoid C]
    (g : A → C) (bad : C → Word n → Prop) (hsize : Fintype.card A < m*2^b)
    (hbound : ∀ c, ∀ S : Finset (Word n), (∀ s ∈ S, bad c s) → S.card ≤ 2^(n/2))
    (S : Finset (Word n))
    (failed : ∀ s ∈ S, ¬ (∀ l : Multiset A, l.card ≤ m → ¬ bad (l.map g).sum s)) :
    S.card ≤ 2^((b+2)*m+n/2) := by
  classical
  obtain ⟨decode, hdecode⟩ := sparse_decoder g hsize
  let codes : Finset (Positions m (2^b)) := univ.filter Monotone
  let fiber : Positions m (2^b) → Finset (Word n) := fun p => univ.filter (bad (decode p))
  have countCodes := Packing.count b codes (fun _ hp => (mem_filter.mp hp).2)
  refine (card_le_card (t:=codes.biUnion fiber) ?_).trans ?_
  · intro s hs
    by_contra hg
    apply failed s hs
    intro l hl h
    obtain ⟨p,hp,eq⟩ := hdecode l hl
    exact hg (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,
      mem_filter.mpr ⟨mem_univ _, eq.symm ▸ h⟩⟩)
  · exact Packing.union_bound _ _ _ _ countCodes
      (fun p _ => hbound (decode p) (fiber p) (fun _ h => (mem_filter.mp h).2))

end Diffraction.General

