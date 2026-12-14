import Diffraction.General.Masks
import Diffraction.Family.Diagonal
import Mathlib.Tactic.Lift

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Pointwise


abbrev Changes := Finset (ℕ × ℕ)

def inside (w h : ℕ) (E : Changes) : Prop := ∀ p ∈ E, p.1 < w ∧ p.2 < h

def possible (w h k : ℕ) : Finset Changes :=
  ((range w ×ˢ range h).powerset).filter (fun E => E.card ≤ k)

@[simp] theorem possible_iff {w h k : ℕ} {E : Changes} :
    E ∈ possible w h k ↔ inside w h E ∧ E.card ≤ k := by
  simp [possible,inside,Finset.subset_iff]

def editSign (p : XY) (a : ℕ × ℕ) : ℤ := if atXY p a.1 a.2 = 1 then -1 else 1

theorem editSign_abs (p : XY) (a : ℕ × ℕ) : (editSign p a).natAbs = 1 := by
  unfold editSign; split <;> rfl

def delta (p : XY) (E : Changes) : XY :=
  ∑ a ∈ E, dot a.1 a.2 (editSign p a)

def editedMask (p : XY) (E : Changes) := p + delta p E

def occupied (p : XY) : Barrier.Board := fun i j => atXY p i j = 1

theorem at_delta (p : XY) (E : Changes) (x y : ℕ) :
    atXY (delta p E) x y = if (x,y) ∈ E then editSign p (x,y) else 0 := by
  rw [delta,atXY_sum]
  have mul (a : ℕ × ℕ) : atXY (dot a.1 a.2 (editSign p a)) x y =
      if a = (x,y) then editSign p (x,y) else 0 := by
    obtain ⟨i,j⟩ := a
    simp only [dot_at, Nat.cast_inj, Prod.mk.injEq]
    by_cases h : i=x ∧ j=y
    · obtain ⟨rfl,rfl⟩ := h; simp
    · simp [h]
  simp_rw [mul]
  simp

theorem delta_box {w h : ℕ} (p : XY) {E : Changes} (he : inside w h E) :
    InBox w h (delta p E) := by
  intro x y h
  rw [delta, atXY_sum] at h
  obtain ⟨⟨i,j⟩,m,n⟩ := exists_ne_zero_of_sum_ne_zero h
  have b := he _ m
  simp only [dot_at] at n
  split at n
  · simp only at b;omega
  · contradiction

theorem edited_box {w h : ℕ} {p : XY} (hp : InBox w h p) {E : Changes} (he : inside w h E) :
    InBox w h (editedMask p E) := by
  intro x y h
  rw [editedMask,atXY_add] at h
  by_cases hx : atXY p x y = 0
  · rw [hx,zero_add] at h
    exact delta_box p he _ _ h
  exact hp x y hx

theorem edited_coefficient {p : XY} (hp : Binary p) (E : Changes) (x y : ℕ) :
    atXY (editedMask p E) x y =
    if (x,y) ∈ E then 1-atXY p x y else atXY p x y := by
  rw [editedMask,atXY_add,at_delta]
  rcases hp x y with h|h <;> by_cases e : (x,y) ∈ E <;> simp [e,editSign,h]

theorem edited_binary {w h : ℕ} {p : XY} (hp : Binary p) {E : Changes} (he : inside w h E) :
    Binary (editedMask p E) := by
  intro i j
  by_cases x : 0 ≤ i ∧ 0 ≤ j
  · lift i to ℕ using x.1
    lift j to ℕ using x.2
    rw [edited_coefficient hp]
    rcases hp i j with a|a <;> split <;> simp [a]
  · have z : atXY (delta p E) i j = 0 := by
      by_contra m
      have := delta_box p he _ _ m
      omega
    simpa [editedMask,z] using hp i j

theorem edited_occupied {p : XY} (hp : Binary p) (E : Changes) :
    occupied (editedMask p E) = Barrier.edited (occupied p) E := by
  funext i j
  apply propext
  unfold occupied Barrier.edited
  rw [edited_coefficient hp]
  rcases hp i j with a|a <;> by_cases e : (i,j) ∈ E <;> simp [a,e]

theorem delta_injective (p : XY) : Function.Injective (delta p) := by
  intro E F eq
  ext ⟨x,y⟩
  have h := congrArg (fun a => atXY a x y) eq
  have nz : editSign p (x,y) ≠ 0 := by unfold editSign;split <;> decide
  simp only [at_delta] at h
  by_cases hx : (x,y) ∈ E <;> by_cases hy : (x,y) ∈ F <;> simp_all

@[simp] theorem delta_zero (p : XY) (E : Changes) : delta p E = 0 ↔ E = ∅ := by
  have a : delta p ∅ = 0 := by simp [delta]
  rw [← a]
  exact (delta_injective p).eq_iff

theorem avoid_site {α : Type*} (s : Finset α) (E : Changes)
    (ax : ℕ × ℕ → ℕ) (assign : α → ℕ) (inj : Function.Injective assign)
    (small : E.card < s.card) :
    ∃ i ∈ s, ∀ p ∈ E, ax p ≠ assign i := by
  have no : ¬s.image assign ⊆ E.image ax := by
    intro h
    have ht := (Finset.card_le_card h).trans Finset.card_image_le
    rw [Finset.card_image_of_injective _ inj] at ht
    omega
  obtain ⟨_,hi,hn⟩ := Finset.not_subset.mp no
  obtain ⟨i,his,rfl⟩ := mem_image.mp hi
  exact ⟨i,his,fun p hp he => hn (mem_image.mpr ⟨p,hp,he⟩)⟩

theorem conductor {k n : ℕ} (hk : 0 < k) (d s : Word n) (hs : VGood k s)
    {E : Changes} (hE : E.card ≤ k) :
    Barrier.crosses (occupied (editedMask (mask false d s) E)) (12*n) := by
  have large := selected_many hk hs
  obtain ⟨j,hj,avoid⟩ := avoid_site (selected s) E Prod.snd (fun i => 9*i.val+4)
    (by intro i l e;dsimp only at e;exact Fin.ext (by omega)) (by omega)
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have hrow (x : ℕ) (hx : x ≤ 12*n-1) :
      occupied (editedMask (mask false d s) E) x (9*j.val+4) := by
    have free : (x,9*j.val+4) ∉ E := fun h => avoid _ h rfl
    rw [edited_occupied (mask_binary _ _ _)]
    refine Or.inl ⟨?_,free⟩
    unfold occupied
    simpa using mask_row d s j (mem_filter.mp hj).2 (x:=x) (by omega) (by omega)
  exact ⟨_, Barrier.row (.start (hrow 0 (by omega))) (Nat.zero_le _) fun i _ h => hrow i h⟩

theorem insulator {k n : ℕ} (hn : k < n) (d s : Word n)
    {E : Changes} (hE : E.card ≤ k) :
    ¬ Family.diagCrosses (occupied (editedMask (mask true d s) E)) (12*n) := by
  obtain ⟨i,_,avoid⟩ := avoid_site (univ : Finset (Fin n)) E Prod.fst (fun i => 12*i.val+5)
    (by intro i l e;dsimp only at e;exact Fin.ext (by omega)) (by simpa using hE.trans_lt hn)
  apply Family.no_diag_of_empty_col (c:=12*i.val+5) (by omega)
  intro y
  have free : (12*i.val+5,y) ∉ E := fun h => avoid _ h rfl
  rw [edited_occupied (mask_binary _ _ _)]
  have empty : ¬occupied (mask true d s) (12*i.val+5) y := by
    unfold occupied; simp [mask_hole]
  simp [Barrier.edited,empty,free]

end Diffraction.General
