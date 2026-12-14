import Diffraction.Routing.Basic

/-! Disjoint face-to-face paths through a cross tile. Each route has a
label recovered from *any* site on it, including the bend. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Routing
open Finset Function
variable {ι : Type*} [DecidableEq ι] {m : ℕ} {u v : Point ι}

/-- A finite face walk in a specified set of sites. -/
inductive Link (P : Point ι → Prop) (u : Point ι) : Point ι → Prop
  | start (h : P u) : Link P u u
  | step {v w : Point ι} (prev : Link P u v) (hw : P w) (adj : Face v w) : Link P u w

omit [DecidableEq ι] in
theorem Link.trans {P : Point ι → Prop} {w : Point ι} (a : Link P u v)
    (b : Link P v w) : Link P u w := by
  induction b with
  | start => exact a
  | step _ h adj ih => exact .step ih h adj

theorem Link.line {P : Point ι → Prop} (i : ι) (z : ℤ)
    (path : ∀ t, min (u i) z ≤ t → t ≤ max (u i) z → P (update u i t)) :
    Link P u (update u i z) := by
  suffices ∀ t, min (u i) z ≤ t → t ≤ max (u i) z → Link P u (update u i t) from
    this z (by omega) (by omega)
  intro t
  induction t using Int.inductionOn' (b := u i) with
  | zero =>
    intro lo hi
    have h := path _ lo hi
    simpa using Link.start (P:=P) (u:=u) (by simpa using h)
  | succ k h ih =>
    intro lo hi
    refine .step (ih (by omega) (by omega)) (path _ lo hi) ⟨i,.inl ?_,?_⟩
    · simp
    · exact fun j hj => by simp [hj]
  | pred k h ih =>
    intro lo hi
    refine .step (ih (by omega) (by omega)) (path _ lo hi) ⟨i,.inr ?_,?_⟩
    · simp
    · exact fun j hj => by simp [hj]

abbrev Port (ι : Type*) := ι × Bool

def edge (m : ℕ) (high : Bool) : ℤ := if high then 3*(m:ℤ)-1 else 0

theorem edge_range (hm : 0 < m) (s : Bool) : 0 ≤ edge m s ∧ edge m s < 3*(m:ℤ) := by
  unfold edge
  split <;> omega

/-- The coordinate in the direction of a given face, measured from that face. -/
def depth (m : ℕ) (high : Bool) (t : ℤ) := if high then 3*(m:ℤ)-1-t else t

@[simp] theorem depth_twice (m : ℕ) (s : Bool) (t : ℤ) : depth m s (depth m s t) = t := by
  cases s <;> simp [depth]

theorem depth_middle (s : Bool) {t : ℤ} (h : Middle m t) : Middle m (depth m s t) := by
  unfold Middle depth at *
  split <;> omega

theorem arm_range {s : Bool} {t j : ℤ} (hj : Middle m j)
    (hlo : min (edge m s) j ≤ t) (hhi : t ≤ max (edge m s) j) :
    (0 ≤ t ∧ t < 3*(m:ℤ)) ∧ depth m s t ≤ depth m s j := by
  cases s <;> simp only [edge,depth,Bool.false_eq_true,↓reduceIte,Middle] at * <;> omega

/-- For a turn, the larger oriented coordinate records the incoming lane.
For a straight route both changing coordinates coincide and are ignored. -/
def label (m : ℕ) (a b : Port ι) (w : Point ι) : Point ι := fun i =>
  if i = a.1 then edge m a.2 else if i = b.1 then
    depth m b.2 (max (depth m a.2 (w a.1)) (depth m b.2 (w b.1))) else w i

variable [Fintype ι] {a b : Port ι}

def patch (m : ℕ) (a : Port ι) : Mask ι :=
  Fintype.piFinset fun i =>
    if i = a.1 then {edge m a.2} else Ico (m:ℤ) (2*(m:ℤ))

theorem mem_patch : u ∈ patch m a ↔
    u a.1 = edge m a.2 ∧ ∀ i, i ≠ a.1 → Middle m (u i) := by
  rw [patch, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨by simpa using h a.1,fun i hi => ?_⟩
    simpa [hi,Middle] using h i
  · rintro ⟨ha,h⟩ i
    by_cases hi : i = a.1
    · simp [hi,ha]
    · simpa [hi,Middle] using h i hi

theorem card_patch (m : ℕ) (a : Port ι) :
    (patch m a).card = m^(Fintype.card ι-1) := by
  rw [patch, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ a.1)]
  simp only [↓reduceIte, card_singleton, one_mul]
  refine (prod_eq_pow_card (b:=m) ?_).trans (by rw [card_erase_of_mem (mem_univ _), card_univ])
  intro i hi
  rw [if_neg (mem_erase.mp hi).1, Int.card_Ico]
  omega

theorem arm_tile (i : ι) (hi : 0 ≤ u i ∧ u i < 3*(m:ℤ))
    (h : ∀ j, j ≠ i → Middle m (u j)) : u ∈ tile ι m := by
  rw [mem_tile]
  constructor
  · intro j
    by_cases he : j = i
    · exact he.symm ▸ hi
    · have hj := h j he
      unfold Middle at hj
      omega
  · intro j k hjk
    by_cases he : j = i
    · exact .inr (h k (by rintro rfl; exact hjk he))
    · exact .inl (h j he)

theorem patch_tile (hm : 0 < m) (hu : u ∈ patch m a) : u ∈ tile ι m := by
  obtain ⟨e,h⟩ := mem_patch.mp hu
  exact arm_tile a.1 (e.symm ▸ edge_range hm a.2) h

private theorem label_eq (hu : u ∈ patch m a)
    (rest : ∀ i, i ≠ a.1 → i ≠ b.1 → v i = u i)
    (turn : a.1 ≠ b.1 → max (depth m a.2 (v a.1)) (depth m b.2 (v b.1)) =
      depth m b.2 (u b.1)) : label m a b v = u := by
  funext i
  by_cases hi : i = a.1
  · simp [label,hi,(mem_patch.mp hu).1]
  by_cases hj : i = b.1
  · subst i
    simp [label, hi, turn (Ne.symm hi)]
  · simp [label,hi,hj,rest i hi hj]

/-- Every point of the entry patch reaches the chosen exit patch. The
constant label of the walk prevents two different entries from meeting. -/
theorem route (hm : 0 < m) (a b : Port ι) (hu : u ∈ patch m a) :
    ∃ v ∈ patch m b, Link (fun w => w ∈ tile ι m ∧ label m a b w = u) u v := by
  obtain ⟨start,transverse⟩ := mem_patch.mp hu
  by_cases same : a.1 = b.1
  · refine ⟨update u a.1 (edge m b.2),mem_patch.mpr ⟨?_,?_⟩,?_⟩
    · simp [same]
    · intro i hi
      have h : i ≠ a.1 := same.symm ▸ hi
      simpa only [update_of_ne h] using transverse i h
    · apply Link.line
      intro t lo hi
      rw [start] at lo hi
      constructor
      · apply arm_tile a.1
        · rw [update_self]
          have := edge_range hm a.2
          have := edge_range hm b.2
          omega
        · intro i h
          rw [update_of_ne h]
          exact transverse i h
      · exact label_eq hu (fun _ h _ => update_of_ne h _ _)
          (fun ne => False.elim (ne same))
  · let j := depth m a.2 (depth m b.2 (u b.1))
    let c := update u a.1 j
    have hj : Middle m j :=
      depth_middle _ (depth_middle _ (transverse b.1 (Ne.symm same)))
    have ca : c a.1 = j := update_self _ _ _
    have cb : c b.1 = u b.1 := update_of_ne (Ne.symm same) _ _
    have hc (i : ι) (hi : i ≠ b.1) : Middle m (c i) := by
      by_cases he : i = a.1
      · rwa [he,ca]
      · rw [show c i = u i by exact update_of_ne he _ _]
        exact transverse i he
    have first : Link (fun w => w ∈ tile ι m ∧ label m a b w = u) u c := by
      apply Link.line
      intro t lo hi
      rw [start] at lo hi
      obtain ⟨ht,dep⟩ := arm_range hj lo hi
      constructor
      · apply arm_tile a.1
        · rwa [update_self]
        · intro i h
          rw [update_of_ne h]
          exact transverse i h
      · apply label_eq hu (fun _ h _ => update_of_ne h _ _)
        intro _
        rw [update_self, update_of_ne (Ne.symm same)]
        dsimp only [j] at dep
        rw [depth_twice] at dep
        exact max_eq_right dep
    refine ⟨update c b.1 (edge m b.2),mem_patch.mpr ⟨update_self _ _ _,?_⟩,first.trans ?_⟩
    · intro i hi
      rw [update_of_ne hi]
      exact hc i hi
    · apply Link.line
      intro t lo hi
      rw [cb,min_comm] at lo
      rw [cb,max_comm] at hi
      obtain ⟨ht,dep⟩ := arm_range (transverse _ (Ne.symm same)) lo hi
      constructor
      · apply arm_tile b.1
        · rwa [update_self]
        · intro i h
          rw [update_of_ne h]
          exact hc i h
      · apply label_eq hu
        · intro i ha hb
          rw [update_of_ne hb]
          exact update_of_ne ha _ _
        · intro _
          rw [update_of_ne same, ca, update_self]
          dsimp only [j]
          rw [depth_twice]
          exact max_eq_left dep

end Diffraction.Routing

