import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

/-! Arbitrary integer block sizes. Coordinates start at the upper left.
Edits are an arbitrary finite set of toggles. Our lower bounds even allow
the adversary to add sites outside the rectangle in the nonnegative quadrant. -/
set_option autoImplicit false
namespace Diffraction.Barrier

abbrev Board := ℕ → ℕ → Prop
abbrev Edits := Finset (ℕ × ℕ)

def edited (P : Board) (E : Edits) : Board := fun x y =>
  (P x y ∧ (x,y) ∉ E) ∨ (¬P x y ∧ (x,y) ∈ E)

inductive Reach (P : Board) : ℕ → ℕ → Prop where
  | start {y} : P 0 y → Reach P 0 y
  | step {x y i j} : Reach P x y → P i j →
    ((x+1 = i ∨ i+1 = x) ∧ y = j ∨ x = i ∧ (y+1 = j ∨ j+1 = y)) → Reach P i j

def crosses (P : Board) (w : ℕ) : Prop := ∃ y, Reach P (w-1) y

theorem row {P : Board} {x a y : ℕ} (h : Reach P a y)
    (le : a ≤ x) (run : ∀ i, a < i → i ≤ x → P i y) : Reach P x y := by
  induction x, le using Nat.le_induction with
  | base => exact h
  | succ j lj ih =>
    exact Reach.step (ih (fun i lo hi => run i lo (by omega)))
      (run (j+1) (by omega) (le_refl _)) (.inl ⟨.inl rfl,rfl⟩)

theorem barrier {P : Board} {c : ℕ} (hole : ∀ j, ¬ P c j)
    {x y : ℕ} (p : Reach P x y) : x < c := by
  induction p with
  | @start y h =>
    have : 0 ≠ c := by rintro rfl; exact hole y h
    omega
  | @step x y i j p hij near ih =>
    have : i ≠ c := by rintro rfl; exact hole j hij
    omega

theorem untouched (E : Edits) (axis : ℕ × ℕ → ℕ) (a n : ℕ) (he : E.card < n) :
    ∃ i, a ≤ i ∧ i < a+n ∧ ∀ p ∈ E, axis p ≠ i := by
  have fail : ¬ Finset.Ico a (a+n) ⊆ E.image axis := by
    intro sub
    have h := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [Nat.card_Ico] at h
    omega
  obtain ⟨i,hi,no⟩ := Finset.not_subset.mp fail
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
  exact ⟨i,h1,h2,fun p hp eq => no (Finset.mem_image.mpr ⟨p,hp,eq⟩)⟩

-- The half-open intervals below are precisely the runs of 1s in the
-- twelve-by-three masks, stretched by s horizontally and r vertically.
def A (r s : ℕ) : Board := fun x y =>
  (y < r ∧ ((2*s ≤ x ∧ x < 3*s) ∨ (4*s ≤ x ∧ x < 5*s) ∨
             (8*s ≤ x ∧ x < 9*s) ∨ (10*s ≤ x ∧ x < 11*s))) ∨
  (r ≤ y ∧ y < 2*r ∧ x < 12*s) ∨
  (2*r ≤ y ∧ y < 3*r ∧ ((3*s ≤ x ∧ x < 5*s) ∨ (7*s ≤ x ∧ x < 8*s) ∨
                         (10*s ≤ x ∧ x < 12*s)))

def B (r s : ℕ) : Board := fun x y =>
  (y < r ∧ ((2*s ≤ x ∧ x < 3*s) ∨ (8*s ≤ x ∧ x < 9*s))) ∨
  (r ≤ y ∧ y < 2*r ∧ (x < 2*s ∨ (3*s ≤ x ∧ x < 6*s) ∨ (7*s ≤ x ∧ x < 10*s) ∨
                        (11*s ≤ x ∧ x < 12*s))) ∨
  (2*r ≤ y ∧ y < 3*r ∧ ((s ≤ x ∧ x < 6*s) ∨ (7*s ≤ x ∧ x < 12*s)))

theorem contact {r s : ℕ} (hs : 0 < s) (y : ℕ) :
    (A r s 0 y ↔ B r s 0 y) ∧ (A r s (12*s-1) y ↔ B r s (12*s-1) y) := by
  unfold A B
  omega

theorem wire_survives {r s : ℕ} (hs : 0 < s) {E : Edits} (he : E.card < r) :
    crosses (edited (A r s) E) (12*s) := by
  obtain ⟨y,yl,yu,free⟩ := untouched E Prod.snd r r he
  have alive (x : ℕ) (hx : x < 12*s) : edited (A r s) E x y :=
    .inl ⟨.inr (.inl ⟨yl, by omega, hx⟩),fun h => free (x,y) h rfl⟩
  exact ⟨y, row (.start (alive 0 (by omega))) (Nat.zero_le _)
    (fun i _ hi => alive i (by omega))⟩

theorem gap_survives {r s : ℕ} {E : Edits} (he : E.card < s) :
    ¬ crosses (edited (B r s) E) (12*s) := by
  obtain ⟨c,cl,cu,free⟩ := untouched E Prod.fst (6*s) s he
  have empty (j : ℕ) : ¬ edited (B r s) E c j := by
    rintro (⟨h,_⟩ | ⟨_,h⟩)
    · unfold B at h
      omega
    · exact free (c,j) h rfl
  rintro ⟨y,p⟩
  have := barrier empty p
  omega

theorem wire_cut {r s : ℕ} (hs : 0 < s) :
    ∃ E : Edits, E.card ≤ r ∧ ¬ crosses (edited (A r s) E) (12*s) := by
  let E : Edits := (Finset.Ico r (2*r)).image (fun y => (0,y))
  refine ⟨E,?_,?_⟩
  · apply Finset.card_image_le.trans
    rw [Nat.card_Ico]
    omega
  · have empty : ∀ y, ¬ edited (A r s) E 0 y := by
      intro y
      have hm : (0,y) ∈ E ↔ r ≤ y ∧ y < 2*r := by
        simp [E, Finset.mem_image]
      unfold edited A
      rw [hm]
      omega
    rintro ⟨y,p⟩
    exact (Nat.not_lt_zero _) (barrier empty p)

theorem bridge {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    ∃ E : Edits, E.card ≤ s ∧ crosses (edited (B r s) E) (12*s) := by
  let E : Edits := (Finset.Ico (6*s) (7*s)).image (fun x => (x,2*r))
  refine ⟨E,?_,2*r,?_⟩
  · apply Finset.card_image_le.trans
    rw [Nat.card_Ico]
    omega
  · have hm (x y : ℕ) : (x,y) ∈ E ↔ 6*s ≤ x ∧ x < 7*s ∧ y = 2*r := by
      simp [E, Finset.mem_image, eq_comm, and_assoc]
    have mid (i : ℕ) (hi : i ≤ s) : edited (B r s) E i (2*r-1) := by
      unfold edited B
      rw [hm]
      omega
    have bottom (i : ℕ) (lo : s ≤ i) (hi : i < 12*s) : edited (B r s) E i (2*r) := by
      unfold edited B
      rw [hm]
      omega
    have entry : Reach (edited (B r s) E) s (2*r-1) :=
      row (.start (mid 0 (Nat.zero_le _))) (Nat.zero_le _) (fun i _ hi => mid i hi)
    have bend := Reach.step entry (bottom s (le_refl _) (by omega))
      (.inr ⟨rfl,.inl (by omega)⟩)
    exact row bend (by omega) (fun i lo hi => bottom i (by omega) (by omega))

/-- Cell-count obstruction. Only the counting inequalities are assumed.
The additional edge-count obstruction is given in the accompanying text. -/
theorem area_lower {r s w h n : ℤ} (hr : 0 ≤ r) (hw : s < w)
    (live : r*w ≤ n) (dead : n ≤ (w-s)*h) (positive : 0 ≤ w) :
    4*r*s ≤ w*h := by
  have h1 := mul_le_mul_of_nonneg_right (live.trans dead) positive
  have h2 := mul_nonneg hr (sq_nonneg (w - 2*s))
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hw)
  nlinarith

#print axioms contact
#print axioms wire_survives
#print axioms gap_survives
#print axioms wire_cut
#print axioms bridge
#print axioms area_lower
end Diffraction.Barrier
