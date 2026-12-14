import Diffraction.Family.Diagonal
import Diffraction.Repeater

/-! Sharp edit distances, using in-box changes of the prescribed sign for
the matching upper bounds. The lower bounds apply even to mixed toggles. -/
set_option autoImplicit false
namespace Diffraction.Family
open Barrier Finset

def Within (w h : ℕ) (E : Edits) : Prop := ∀ e ∈ E, e.1 < w ∧ e.2 < h

def WireAtLeast (cross : Board → ℕ → Prop) (P : Board) (w h r : ℕ) : Prop :=
  ∀ E : Edits, Within w h E → E.card < r → cross (edited P E) w

def GapAtLeast (cross : Board → ℕ → Prop) (P : Board) (w h s : ℕ) : Prop :=
  ∀ E : Edits, Within w h E → E.card < s → ¬ cross (edited P E) w

def Wire (cross : Board → ℕ → Prop) (P : Board) (w h r : ℕ) : Prop :=
  WireAtLeast cross P w h r ∧ ∃ E : Edits, Within w h E ∧ E.card = r ∧
    (∀ e ∈ E, P e.1 e.2) ∧ ¬ cross (edited P E) w

def Gap (cross : Board → ℕ → Prop) (P : Board) (w h s : ℕ) : Prop :=
  GapAtLeast cross P w h s ∧ ∃ E : Edits, Within w h E ∧ E.card = s ∧
    (∀ e ∈ E, ¬ P e.1 e.2) ∧ cross (edited P E) w

/-- Column two is populated precisely in the middle band. -/
private theorem cut (r s : ℕ) :
    ∃ E : Edits, Within (7*s+5) (3*r) E ∧ E.card = r ∧
      (∀ e ∈ E, Repeater.live r s e.1 e.2) ∧ ¬diagCrosses (edited (Repeater.live r s) E) (7*s+5) := by
  let E : Edits := (Ico r (2*r)).image (fun y => (2,y))
  have hm (x y : ℕ) : (x,y) ∈ E ↔ x = 2 ∧ r ≤ y ∧ y < 2*r := by
    simp [E,mem_image,eq_comm,and_assoc]
    omega
  refine ⟨E,?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩ he
    rw [hm] at he
    dsimp
    omega
  · unfold E
    rw [card_image_of_injective _ (by intro i j e; exact congrArg Prod.snd e),
      Nat.card_Ico]
    omega
  · rintro ⟨x,y⟩ he
    rw [hm] at he
    exact .inr (.inl ⟨he.2.1, he.2.2, by dsimp; omega⟩)
  · apply no_diag_of_empty_col (c := 2) (by omega)
    intro y
    unfold edited Repeater.live
    rw [hm]
    omega

/-- Fewer than s changes always leave an untouched empty column. -/
theorem interrupted {r s : ℕ} {E : Edits} (he : E.card < s) :
    ¬diagCrosses (edited (Repeater.dead r s) E) (7*s+5) := by
  obtain ⟨i,_,hi,free⟩ := untouched E (fun p => p.1/7) 0 s he
  apply no_diag_of_empty_col (c := 7*i+5) (by omega)
  intro y
  rintro (⟨h,_⟩ | ⟨_,h⟩)
  · unfold Repeater.dead at h
    omega
  · apply free (7*i+5,y) h
    change (7*i+5)/7 = i
    omega

/-- Fill the missing sites in the last row of the top band and turn down
once at the penultimate column. -/
private theorem bridge {r : ℕ} (hr : 0 < r) (s : ℕ) :
    ∃ E : Edits, Within (7*s+5) (3*r) E ∧ E.card = s ∧
      (∀ e ∈ E, ¬Repeater.dead r s e.1 e.2) ∧ crosses (edited (Repeater.dead r s) E) (7*s+5) := by
  let E : Edits := (range s).image (fun i => (7*i+5,r-1))
  have hm (x y : ℕ) : (x,y) ∈ E ↔ x%7 = 5 ∧ x < 7*s ∧ y = r-1 := by
    simp only [E,mem_image,mem_range,Prod.mk.injEq]
    constructor
    · rintro ⟨j,hj,rfl,rfl⟩
      omega
    · rintro ⟨hx,hx',hy⟩
      exact ⟨x/7,by omega,by omega,by omega⟩
  refine ⟨E,?_,?_,?_,r,?_⟩
  · rintro ⟨x,y⟩ he
    rw [hm] at he
    dsimp
    omega
  · unfold E
    rw [card_image_of_injective, card_range]
    intro i j e
    simp only [Prod.mk.injEq] at e
    omega
  · rintro ⟨x,y⟩ he
    rw [hm] at he
    unfold Repeater.dead
    dsimp
    omega
  · have top (i : ℕ) (hi : i ≤ 7*s+3) : edited (Repeater.dead r s) E i (r-1) := by
      unfold edited Repeater.dead
      rw [hm]
      omega
    have mid (i : ℕ) (lo : 7*s+3 ≤ i) (hi : i ≤ 7*s+4) : edited (Repeater.dead r s) E i r := by
      unfold edited Repeater.dead
      rw [hm]
      omega
    have h : Reach (edited (Repeater.dead r s) E) (7*s+3) (r-1) :=
      row (.start (top 0 (by omega))) (Nat.zero_le _) (fun i _ hi => top i hi)
    have bend := Reach.step h (mid (7*s+3) (by omega) (by omega))
      (.inr ⟨rfl,.inl (by omega)⟩)
    exact row bend (by omega) (fun i lo hi => mid i (by omega) (by omega))

theorem distances {r : ℕ} (hr : 0 < r) (s : ℕ) :
    Wire crosses (Repeater.live r s) (7*s+5) (3*r) r ∧
    Wire diagCrosses (Repeater.live r s) (7*s+5) (3*r) r ∧
    Gap crosses (Repeater.dead r s) (7*s+5) (3*r) s ∧
    Gap diagCrosses (Repeater.dead r s) (7*s+5) (3*r) s := by
  obtain ⟨D,hD,cd,occ,broken⟩ := cut r s
  obtain ⟨F,hF,cf,empty,path⟩ := bridge hr s
  exact ⟨⟨fun _ _ he => Repeater.resilient he,D,hD,cd,occ,mt diag_of_crosses broken⟩,
    ⟨fun _ _ he => diag_of_crosses (Repeater.resilient he),D,hD,cd,occ,broken⟩,
    ⟨fun _ _ he => Repeater.interrupted he,F,hF,cf,empty,path⟩,
    ⟨fun _ _ he => interrupted he,F,hF,cf,empty,diag_of_crosses path⟩⟩

end Diffraction.Family
