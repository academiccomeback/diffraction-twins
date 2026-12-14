import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.Lattice.Nat

/-! Theorem 7. Finite integer boxes, arbitrary finite axes, two adjacency
rules, and minimum numbers of edited sites. An optional coordinate constraint
on each axis makes planar and unrestricted additions instances of one model. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Routing
open Finset

abbrev Point (ι : Type*) := ι → ℤ
abbrev Mask (ι : Type*) := Finset (Point ι)
abbrev Lock (ι : Type*) := ι → Option ℤ

variable {ι : Type*} {m : ℕ} {x : ι} {w p q : Point ι}
  {A B : Mask ι} {step : Point ι → Point ι → Prop}

def Face (p q : Point ι) : Prop :=
  ∃ i, (q i = p i+1 ∨ p i = q i+1) ∧ ∀ j, j ≠ i → q j = p j

def Corner (p q : Point ι) : Prop :=
  p ≠ q ∧ ∀ i, p i ≤ q i+1 ∧ q i ≤ p i+1

theorem face_corner (h : Face p q) : Corner p q := by
  obtain ⟨i,adj,e⟩ := h
  constructor
  · rintro rfl
    omega
  · intro j
    by_cases hj : j = i
    · subst j
      omega
    · rw [e j hj]
      omega

/-- The first site must already be present on the left electrode. -/
inductive Reach (x : ι) (step : Point ι → Point ι → Prop) (A : Mask ι) : Point ι → Prop
  | start {p : Point ι} (mem : p ∈ A) (left : p x = 0) : Reach x step A p
  | next {p q : Point ι} (prev : Reach x step A p) (mem : q ∈ A) (adj : step p q) : Reach x step A q

def Cross (x : ι) (step : Point ι → Point ι → Prop) (w : Point ι) (A : Mask ι) : Prop :=
  ∃ p, Reach x step A p ∧ p x + 1 = w x

theorem Reach.mem (h : Reach x step A p) : p ∈ A := by
  cases h with
  | start h => exact h
  | next _ h => exact h

theorem Reach.mono (h : Reach x step A p) (sub : A ⊆ B) :
    Reach x step B p := by
  induction h with
  | start hp hx => exact .start (sub hp) hx
  | next _ hq adj ih => exact .next ih (sub hq) adj

theorem Reach.rel (h : Reach x step A p) {other : Point ι → Point ι → Prop}
    (imp : ∀ {u v}, step u v → other u v) : Reach x other A p := by
  induction h with
  | start hp hx => exact .start hp hx
  | next _ hq adj ih => exact .next ih hq (imp adj)

def Middle (m : ℕ) (u : ℤ) : Prop := (m:ℤ) ≤ u ∧ u < 2*(m:ℤ)
def spread (m : ℕ) (p : Point ι) : Point ι := fun i => 3*(m:ℤ)*p i
def place (m : ℕ) (p u : Point ι) : Point ι := fun i => 3*(m:ℤ)*p i + u i

/-- Each coordinate of the tiled point uniquely determines its coarse block. -/
theorem block_coord {a b u v : ℤ} (hm : 0 < m)
    (hu : 0 ≤ u ∧ u < 3*(m:ℤ)) (hv : 0 ≤ v ∧ v < 3*(m:ℤ))
    (h : 3*(m:ℤ)*a + u = 3*(m:ℤ)*b + v) : a = b := by
  have pos : 0 ≤ 3*(m:ℤ) := by omega
  rcases lt_trichotomy a b with hlt | he | hgt
  · have := mul_le_mul_of_nonneg_left (show a+1 ≤ b by omega) pos
    nlinarith
  · exact he
  · have := mul_le_mul_of_nonneg_left (show b+1 ≤ a by omega) pos
    nlinarith

theorem place_face (m : ℕ) (p : Point ι) {u v : Point ι} (h : Face u v) :
    Face (place m p u) (place m p v) := by
  obtain ⟨i,adj,rest⟩ := h
  refine ⟨i,?_,fun j hj => by simp only [place,rest j hj]⟩
  unfold place
  omega

variable [DecidableEq ι] [Fintype ι]

def box (w : Point ι) : Mask ι := Fintype.piFinset fun i => Ico (0:ℤ) (w i)

@[simp] theorem mem_box : p ∈ box w ↔ ∀ i, 0 ≤ p i ∧ p i < w i := by
  simp only [box, Fintype.mem_piFinset, mem_Ico]

/-- At most one coordinate lies outside the middle third. -/
def tile (ι : Type*) [DecidableEq ι] [Fintype ι] (m : ℕ) : Mask ι := by
  classical
  exact (box (fun _ => 3*(m:ℤ))).filter fun u =>
    ∀ i j, i ≠ j → Middle m (u i) ∨ Middle m (u j)

theorem mem_tile {u : Point ι} :
    u ∈ tile ι m ↔ (∀ i, 0 ≤ u i ∧ u i < 3*(m:ℤ)) ∧
      ∀ i j, i ≠ j → Middle m (u i) ∨ Middle m (u j) := by
  classical
  simp only [tile, mem_filter, mem_box]

def liftMask (m : ℕ) (A : Mask ι) : Mask ι :=
  (A ×ˢ tile ι m).image fun z => place m z.1 z.2

theorem mem_lift {r : Point ι} :
    r ∈ liftMask m A ↔ ∃ p ∈ A, ∃ u ∈ tile ι m, place m p u = r := by
  simp [liftMask, mem_image, and_assoc]

theorem place_unique (hm : 0 < m) {u v : Point ι} (hu : u ∈ tile ι m)
    (hv : v ∈ tile ι m) (e : place m p u = place m q v) : p = q ∧ u = v := by
  have ep : p = q := by
    funext i
    exact block_coord hm ((mem_tile.mp hu).1 i) ((mem_tile.mp hv).1 i) (congrFun e i)
  subst q
  exact ⟨rfl,funext fun i => add_left_cancel (congrFun e i)⟩

theorem place_injOn (hm : 0 < m) (A : Mask ι) :
    Set.InjOn (fun z : Point ι × Point ι => place m z.1 z.2) ↑(A ×ˢ tile ι m) := by
  rintro ⟨p,u⟩ hp ⟨q,v⟩ hq he
  obtain ⟨rfl,rfl⟩ := place_unique (p:=p) (q:=q) hm
    (mem_product.mp hp).2 (mem_product.mp hq).2 he
  rfl

theorem card_lift (hm : 0 < m) (A : Mask ι) :
    (liftMask m A).card = A.card * (tile ι m).card := by
  rw [liftMask, card_image_of_injOn (place_injOn hm A), card_product]

theorem lift_inside (hA : A ⊆ box w) : liftMask m A ⊆ box (spread m w) := by
  intro r hr
  obtain ⟨p,hp,u,hu,rfl⟩ := mem_lift.mp hr
  rw [mem_box]
  intro i
  have hi := (mem_box.mp (hA hp)) i
  have hui := (mem_tile.mp hu).1 i
  have hn : 0 ≤ 3*(m:ℤ) := by omega
  have up := mul_le_mul_of_nonneg_left (show p i+1 ≤ w i by omega) hn
  have lo := mul_nonneg hn hi.1
  unfold place spread
  constructor <;> nlinarith

/-- Fewest occupied sites whose deletion prevents a face crossing. -/
def wire (x : ι) (w : Point ι) (A : Mask ι) : ℕ :=
  sInf {n | ∃ E ⊆ A, E.card = n ∧ ¬ Cross x Face w (A \ E)}

omit [DecidableEq ι] in
theorem wire_le {E : Mask ι} (hE : E ⊆ A) (h : ¬ Cross x Face w (A \ E)) :
    wire x w A ≤ E.card :=
  Nat.sInf_le ⟨E,hE,rfl,h⟩

omit [DecidableEq ι] in
theorem wire_spec (x : ι) (w : Point ι) (A : Mask ι) :
    ∃ E ⊆ A, E.card = wire x w A ∧ ¬ Cross x Face w (A \ E) := by
  apply Nat.sInf_mem (s := {n | ∃ E ⊆ A, E.card = n ∧ ¬ Cross x Face w (A \ E)})
  refine ⟨A.card,A,Subset.refl _,rfl,?_⟩
  rintro ⟨p,hp,_⟩
  simpa using hp.mem

def scope (w : Point ι) (L : Lock ι) : Mask ι := by
  classical
  exact (box w).filter fun p => ∀ i a, L i = some a → p i = a

theorem mem_scope {L : Lock ι} :
    p ∈ scope w L ↔ p ∈ box w ∧ ∀ i a, L i = some a → p i = a := by
  classical
  simp only [scope, mem_filter]

def free (ι : Type*) : Lock ι := fun _ => none

@[simp] theorem scope_free (w : Point ι) : scope w (free ι) = box w := by
  ext p
  simp [mem_scope, free]

/-- Minimum additions inside an allowed slice. Unselected sites of the
original mask cannot participate in the path. -/
def gapIn (x : ι) (step : Point ι → Point ι → Prop) (w : Point ι)
    (L : Lock ι) (A : Mask ι) : ℕ :=
  sInf {n | ∃ E ⊆ scope w L \ A, E.card = n ∧
    Cross x step w ((A ∩ scope w L) ∪ E)}

def gap (x : ι) (step : Point ι → Point ι → Prop) (w : Point ι) (A : Mask ι) : ℕ :=
  gapIn x step w (free ι) A

end Diffraction.Routing

