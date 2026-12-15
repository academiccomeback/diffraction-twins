import Diffraction.Atlas.P25Blank
import Mathlib.Data.Set.Card

/-! Count ordered pairs where one mask determines the other. For each
disjoint block of sites a binary choice either leaves the entire block
empty or occupies it. Each choice consumes a known number of edits from
each of two independent budgets. -/
set_option autoImplicit false
namespace Diffraction.Atlas.P25
open Finset Routing Enumeration Enumeration.Manifest Enumeration.Grid

def joined : List ℕ → ℕ
  | [] => 0
  | g :: xs => g ||| joined xs

def legal (s : Shape) : List ℕ → Bool
  | [] => true
  | g :: xs => mass s.volume g != 0 && (g &&& joined xs == 0) && legal s xs

def fee (s : Shape) (t g : ℕ) (fill : Bool) :=
  mass s.volume ((g &&& t) ^^^ (if fill then g else 0))

/-- Normalize the two remaining budgets before looking up a subproblem. -/
def resume (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => f 0 0
  | 0, j+1 => f 0 (j+1)
  | i+1, 0 => f (i+1) 0
  | i+1, j+1 => f (i+1) (j+1)

def spend (f : ℕ → ℕ → ℕ) (i j a b : ℕ) : ℕ :=
  if a ≤ i ∧ b ≤ j then resume f (i-a) (j-b) else 0

def ways (s : Shape) (a b : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [],_,_ => 1
  | g :: xs,i,j =>
    let next := ways s a b xs
    spend next i j (fee s a g false) (fee s b g false) +
    spend next i j (fee s a g true) (fee s b g true)

noncomputable section
variable {s : Shape} {a b i j g : ℕ} {xs : List ℕ}
  {A B G T : Routing.Mask Axis} {p : Bool}

def panel (s : Shape) (xs : List ℕ) := pixels s (joined xs)
def fill (s : Shape) (g : ℕ) (p : Bool) := if p then pixels s g else ∅

def Free (s : Shape) (xs : List ℕ) (A : Routing.Mask Axis) : Prop :=
  A ⊆ panel s xs ∧ ∀ g ∈ xs, pixels s g ⊆ A ∨ Disjoint (pixels s g) A

def costAt (s : Shape) (a : ℕ) (xs : List ℕ) (A : Routing.Mask Axis) :=
  distance (panel s xs ∩ pixels s a) A

def family (s : Shape) (a b : ℕ) (xs : List ℕ) (i j : ℕ) : Set (Routing.Mask Axis) :=
  {A | Free s xs A ∧ costAt s a xs A ≤ i ∧ costAt s b xs A ≤ j}

def remaining (s : Shape) (a b : ℕ) (xs : List ℕ) (i j g : ℕ) (p : Bool) :=
  let m := fee s a g p
  let n := fee s b g p
  if m ≤ i ∧ n ≤ j then family s a b xs (i-m) (j-n) else ∅

theorem remaining_iff :
    A ∈ remaining s a b xs i j g p ↔ Free s xs A ∧
      fee s a g p + costAt s a xs A ≤ i ∧ fee s b g p + costAt s b xs A ≤ j := by
  simp only [remaining]
  split
  · simp only [family,Set.mem_ofPred_eq]
    apply and_congr_right
    intro
    omega
  · simp only [Set.notMem_empty,false_iff]
    omega

theorem family_finite (s : Shape) (a b : ℕ) (xs : List ℕ) (i j : ℕ) :
    (family s a b xs i j).Finite :=
  (panel s xs).powerset.finite_toSet.subset fun _ h => mem_powerset.mpr h.1.1

theorem remaining_finite (s : Shape) (a b : ℕ) (xs : List ℕ) (i j g : ℕ) (p : Bool) :
    (remaining s a b xs i j g p).Finite :=
  (panel s xs).powerset.finite_toSet.subset fun _ h =>
    mem_powerset.mpr (remaining_iff.mp h).1.1

theorem block_legal (h : legal s (g :: xs) = true) :
    (pixels s g).Nonempty ∧ Disjoint (pixels s g) (panel s xs) ∧ legal s xs = true := by
  simp only [legal,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,mass_ok] at h
  refine ⟨card_pos.mp (Nat.pos_of_ne_zero h.1.1),disjoint_left.mpr ?_,h.2⟩
  intro p hp ht
  have mem : p ∈ pixels s (g &&& joined xs) := in_and.mpr ⟨hp,ht⟩
  simp [h.1.2,mem_pixels] at mem

theorem panel_cons (s : Shape) (g : ℕ) (xs : List ℕ) :
    panel s (g :: xs) = pixels s g ∪ panel s xs := by
  ext p
  rw [panel,joined,in_or,mem_union]
  rfl

theorem in_panel {u : ℕ} (h : u ∈ xs) : pixels s u ⊆ panel s xs := by
  induction xs with
  | nil => contradiction
  | cons g xs ih =>
    rw [panel_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · exact subset_union_left
    · exact (ih ht).trans subset_union_right

theorem assemble (dis : Disjoint (pixels s g) (panel s xs)) (h : Free s xs A) (p : Bool) :
    Free s (g :: xs) (fill s g p ∪ A) := by
  have sub : fill s g p ⊆ pixels s g := by cases p <;> simp [fill]
  constructor
  · rw [panel_cons]
    exact union_subset_union sub h.1
  intro u hu
  rcases List.mem_cons.mp hu with rfl | ht
  · cases p
    · right
      simpa [fill] using dis.mono_right h.1
    · left
      simp [fill]
  rcases h.2 u ht with m | d
  · exact .inl (m.trans subset_union_right)
  · exact .inr (disjoint_union_right.mpr ⟨dis.symm.mono (in_panel ht) sub,d⟩)

theorem separate (h : Free s (g :: xs) A) :
    Free s xs (A ∩ panel s xs) ∧ ∃ p, A = fill s g p ∪ (A ∩ panel s xs) := by
  constructor
  · refine ⟨inter_subset_right,?_⟩
    intro u hu
    rcases h.2 u (List.mem_cons_of_mem _ hu) with sub | dis
    · exact .inl (subset_inter sub (in_panel hu))
    · exact .inr (dis.mono_right inter_subset_left)
  have sub := h.1
  rw [panel_cons] at sub
  rcases h.2 g List.mem_cons_self with yes | no
  · refine ⟨true,?_⟩
    ext p
    have hp : p ∈ A → p ∈ pixels s g ∨ p ∈ panel s xs := fun h => mem_union.mp (sub h)
    have hm : p ∈ pixels s g → p ∈ A := fun h => yes h
    simp only [fill,↓reduceIte,mem_union,mem_inter]
    tauto
  · refine ⟨false,?_⟩
    ext p
    have hp : p ∈ A → p ∈ pixels s g ∨ p ∈ panel s xs := fun h => mem_union.mp (sub h)
    have hm : p ∈ A → p ∉ pixels s g := fun h => disjoint_left.mp no.symm h
    simp only [fill,Bool.false_eq_true,↓reduceIte,empty_union,mem_inter]
    tauto

theorem undo (dis : Disjoint (pixels s g) (panel s xs)) (h : A ⊆ panel s xs) (p : Bool) :
    (fill s g p ∪ A) ∩ panel s xs = A := by
  have sub : fill s g p ⊆ pixels s g := by cases p <;> simp [fill]
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (dis.mono_left sub),
    empty_union,inter_eq_left.mpr h]

theorem charge (dis : Disjoint (pixels s g) (panel s xs)) (h : A ⊆ panel s xs)
    (p : Bool) (a : ℕ) :
    costAt s a (g :: xs) (fill s g p ∪ A) = fee s a g p + costAt s a xs A := by
  have price : fee s a g p = distance (pixels s g ∩ pixels s a) (fill s g p) := by
    rw [fee,← distance_eq]
    have u : pixels s (g &&& a) = pixels s g ∩ pixels s a := by
      ext q
      rw [in_and,mem_inter]
    rw [u]
    cases p
    · have e : pixels s 0 = ∅ := by ext q; simp [mem_pixels]
      simp [e,fill]
    · simp [fill]
  have sub : fill s g p ⊆ pixels s g := by cases p <;> simp [fill]
  rw [price,costAt,panel_cons,costAt]
  unfold distance
  rw [← card_union_of_disjoint]
  · congr 1
    ext q
    have n : q ∈ pixels s g → q ∉ panel s xs := fun hq => disjoint_left.mp dis hq
    have l : q ∈ A → q ∈ panel s xs := fun hq => h hq
    have r : q ∈ fill s g p → q ∈ pixels s g := fun hq => sub hq
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  · apply dis.mono
    · exact union_subset (sdiff_subset.trans inter_subset_left) (sdiff_subset.trans sub)
    · exact union_subset (sdiff_subset.trans inter_subset_left) (sdiff_subset.trans h)

end
end Diffraction.Atlas.P25
