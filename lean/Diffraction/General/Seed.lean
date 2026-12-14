import Diffraction.General.Size
import Diffraction.Optics
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Pointwise


/-- Row-first diagram, stored as (column,row). These are the s = 1
three-row masks in the paper. The second mask has a gap in column 5. -/
def stencil : Bool → List (ℤ × ℤ)
  | false =>
    [(0,0),(1,0),(4,0),(7,0),(8,0),
     (0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1),(8,1),(9,1),(10,1),(11,1),
     (1,2),(3,2),(7,2),(9,2)]
  | true =>
    [(0,0),(1,0),(2,0),(3,0),(4,0),(6,0),(7,0),(8,0),(9,0),(10,0),
     (0,1),(2,1),(3,1),(4,1),(6,1),(7,1),(8,1),(10,1),(11,1),
     (3,2),(9,2)]

def seed (b : Bool) : XY :=
  ((stencil b).map fun i => dot i.1 i.2 1).sum

@[simp] theorem atXY_zero (x y : ℤ) : atXY 0 x y = 0 := rfl
@[simp] theorem atXY_add (p q : XY) (x y : ℤ) :
    atXY (p+q) x y = atXY p x y + atXY q x y := rfl
@[simp] theorem atXY_sub (p q : XY) (x y : ℤ) :
    atXY (p-q) x y = atXY p x y - atXY q x y := rfl
@[simp] theorem atXY_neg (p : XY) (x y : ℤ) :
    atXY (-p) x y = - atXY p x y := rfl
theorem atXY_sum {α : Type*} (s : Finset α) (f : α → XY) (x y : ℤ) :
    atXY (∑ i ∈ s, f i) x y = ∑ i ∈ s, atXY (f i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [sum_insert hi, atXY_add, ih]

theorem at_of_list (l : List (ℤ × ℤ)) (hl : l.Nodup) (x y : ℤ) :
    atXY ((l.map fun i => dot i.1 i.2 1).sum) x y =
      if (x,y) ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨i,j⟩ := i
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons,List.sum_cons,atXY_add,dot_at,ih hl,List.mem_cons,Prod.mk.injEq]
    by_cases h : i=x ∧ j=y
    · obtain ⟨rfl,rfl⟩ := h
      simp [hn]
    · have h' : ¬(x=i ∧ y=j) := fun a => h ⟨a.1.symm,a.2.symm⟩
      simp [h,h']

theorem seed_at (b : Bool) (x y : ℤ) :
    atXY (seed b) x y = if (x,y) ∈ stencil b then 1 else 0 :=
  at_of_list _ (by cases b <;> decide) _ _

theorem seed_box (b : Bool) : InBox 12 3 (seed b) := by
  have aux : ∀ a ∈ stencil b, 0 ≤ a.1 ∧ a.1 < 12 ∧ 0 ≤ a.2 ∧ a.2 < 3 := by
    cases b <;> decide
  intro x y h
  have mem : (x,y) ∈ stencil b := by simpa [seed_at] using h
  simpa using aux _ mem

theorem seed_ne (b : Bool) : seed b ≠ 0 := by
  intro e
  have g := seed_at b 0 0
  rw [e,atXY_zero] at g
  cases b <;> revert g <;> decide

theorem seed_row {i : ℤ} (lo : 0 ≤ i) (hi : i < 12) : atXY (seed false) i 1 = 1 := by
  rw [seed_at]
  apply if_pos
  simp [stencil]
  omega

theorem seed_gap (j : ℤ) : atXY (seed true) 5 j = 0 := by simp [seed_at,stencil]

theorem seed_ends {i : ℤ} (h : i = 0 ∨ i = 11) (j : ℤ) :
    atXY (seed false) i j = atXY (seed true) i j := by
  rcases h with rfl|rfl <;> simp [seed_at,stencil]

theorem dot_mul (x y b i j c : ℤ) :
    dot x y b * dot i j c = dot (x+i) (y+j) (b*c) := by
  simp [dot]

theorem dot_turn (x y b : ℤ) : turn (dot x y b) = dot (-x) (-y) b := by
  simp [dot]
@[simp] theorem dot_zero : dot 0 0 1 = 1 := by simp [dot,AddMonoidAlgebra.one_def]

def Xcell := dot 1 0 1
def Ycell := dot 0 1 1

set_option maxHeartbeats 2000000 in
theorem seed_product (b : Bool) :
    seed b = dot 11 2 1 * turn (if b then Optics.gap Xcell Ycell else Optics.wire Xcell Ycell) := by
  cases b <;>
    norm_num [stencil,seed,Optics.gap,Optics.wire,Xcell,Ycell,mul_add,add_mul,pow_succ,
      dot_mul,dot_turn] <;> abel

end Diffraction.General
