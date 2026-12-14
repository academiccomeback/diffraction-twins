import Diffraction.Returns.Sites
import Diffraction.Returns.Twins

set_option autoImplicit false
noncomputable section
namespace Diffraction.Returns
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! The contact and functional tests on the twelve non-pristine matches.
All paths here use edge adjacency, with no wrapping. -/

open Barrier

def Match (S T : Pattern) : Prop :=
  ∀ y : ℕ, (occupied (sheet S) 0 y ↔ occupied (sheet T) 0 y) ∧
    (occupied (sheet S) 5 y ↔ occupied (sheet T) 5 y)

def Keeps (E G : Pattern) : Prop :=
  Match (paint false E) (paint true G) ∧
  crosses (occupied (sheet (paint false E))) 6 ∧
  ¬ crosses (occupied (sheet (paint true G))) 6

variable {S T : Pattern}

theorem contacts_iff (hs : Legal S) (ht : Legal T) : Match S T ↔
    ∀ y ∈ range 9, (6*y ∈ S ↔ 6*y ∈ T) ∧ (5+6*y ∈ S ↔ 5+6*y ∈ T) := by
  simp only [Match,occupied_sheet,show 0 < 6 by decide,show 5 < 6 by decide,
    true_and,zero_add]
  refine ⟨fun f y _ => f y,fun g y => ?_⟩
  by_cases h : y < 9
  · exact g y (mem_range.mpr h)
  have outside {U : Pattern} (u : Legal U) {i : ℕ} (big : 54 ≤ i) : i ∉ U :=
    fun e => (u i e).not_ge big
  simp [outside hs (show 54 ≤ 6*y by omega),outside ht (show 54 ≤ 6*y by omega),
    outside hs (show 54 ≤ 5+6*y by omega),outside ht (show 54 ≤ 5+6*y by omega)]

theorem line_path (S : Pattern) (y : ℕ) (h : ∀ i ∈ range 6, i+6*y ∈ S) :
    crosses (occupied (sheet S)) 6 := by
  have f (x : ℕ) (hx : x < 6) : occupied (sheet S) x y :=
    (occupied_sheet _ _ _).mpr ⟨hx,h x (mem_range.mpr hx)⟩
  exact ⟨y, row (.start (f 0 (by decide))) (Nat.zero_le _) fun i _ hi => f i (by omega)⟩

def Near (x y i j : ℕ) : Prop :=
  ((x+1=i ∨ i+1=x) ∧ y=j) ∨ (x=i ∧ (y+1=j ∨ j+1=y))

def Closed (S R : Pattern) : Prop :=
  (∀ i ∈ S, i%6 = 0 → i ∈ R) ∧
  (∀ i ∈ R, i%6 ≠ 5) ∧
  ∀ i ∈ R, ∀ j ∈ S, Near (i%6) (i/6) (j%6) (j/6) → j ∈ R

theorem no_path (S R : Pattern) (h : Closed S R) : ¬ crosses (occupied (sheet S)) 6 := by
  have reached {x y : ℕ} (p : Reach (occupied (sheet S)) x y) : x < 6 ∧ x+6*y ∈ R := by
    induction p with
    | @start y h0 =>
      obtain ⟨b,m⟩ := (occupied_sheet _ _ _).mp h0
      exact ⟨b,h.1 _ m (by omega)⟩
    | @step x y i j _ a e ih =>
      obtain ⟨b,m⟩ := (occupied_sheet _ _ _).mp a
      refine ⟨b,h.2.2 _ ih.2 _ m ?_⟩
      unfold Near
      omega
  rintro ⟨y,hy⟩
  exact h.2.1 _ (reached hy).2 (by omega)

def region : Pattern := {0,1,12,13,24,36,48}

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem tested_contacts {j : ℕ} (hj : j < 12) :
    Match (paint false (first j)) (paint true (second j)) ↔
      j = 1 ∨ j = 4 ∨ j = 7 ∨ j = 10 := by
  obtain ⟨a,b,_⟩ := twin_valid (show j < 13 by omega)
  change Match (imageOf (false,first j)) (imageOf (true,second j)) ↔ _
  rw [contacts_iff (legal_image a) (legal_image b)]
  have f : ∀ i ∈ range 12,
      (∀ y ∈ range 9, (6*y ∈ paint false (first i) ↔ 6*y ∈ paint true (second i)) ∧
        (5+6*y ∈ paint false (first i) ↔ 5+6*y ∈ paint true (second i))) ↔
        i = 1 ∨ i = 4 ∨ i = 7 ∨ i = 10 := by decide +kernel
  exact f j (mem_range.mpr hj)

theorem functional {j : ℕ} (hj : j < 12) :
    Keeps (first j) (second j) ↔ j = 4 ∨ j = 10 := by
  constructor
  · rintro ⟨m,_,off⟩
    rcases (tested_contacts hj).mp m with rfl|rfl|rfl|rfl
    · exact (off (line_path _ 0 (by decide +kernel))).elim
    · exact .inl rfl
    · exact (off (line_path _ 2 (by decide +kernel))).elim
    · exact .inr rfl
  · intro good
    refine ⟨(tested_contacts hj).mpr (by omega),?_⟩
    rcases good with rfl|rfl
    · exact ⟨line_path _ 0 (by decide +kernel),
        no_path _ region (by unfold Closed Near; decide +kernel)⟩
    · exact ⟨line_path _ 2 (by decide +kernel),
        no_path _ region (by unfold Closed Near; decide +kernel)⟩

end Diffraction.Returns
