import Diffraction.General.Words
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Coefficients, reversal, finite support and the exact autocorrelation distance.
An index is (column, row), starting at zero. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset

def atXY (p : XY) (x y : ℤ) : ℤ := (p.coeff x).coeff y
def revY : Y →+* Y := mapDomainRingHom ℤ (AddEquiv.neg ℤ).toAddMonoidHom
def turn : XY →+* XY :=
  (mapRingHom ℤ revY).comp (mapDomainRingHom Y (AddEquiv.neg ℤ).toAddMonoidHom)
def liftY : Y →+* XY := singleZeroRingHom
def dot (x y b : ℤ) : XY := single x (single y b : Y)
def InBox (w h : ℕ) (p : XY) : Prop :=
  ∀ x y : ℤ, atXY p x y ≠ 0 → 0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < h
def Binary (p : XY) : Prop := ∀ x y : ℤ, atXY p x y = 0 ∨ atXY p x y = 1
def corr (p : XY) := p * turn p
def energy (p : XY) : ℤ :=
  ∑ x ∈ Columns p, ∑ y ∈ (p.coeff x).coeff.support, (atXY p x y)^2
def mass (p : XY) : ℕ := ∑ x ∈ Columns p, weight (p.coeff x)

theorem coeff_neg_dom {R : Type*} [Semiring R] (p : AddMonoidAlgebra R ℤ) (z : ℤ) :
    ((mapDomainRingHom R (AddEquiv.neg ℤ).toAddMonoidHom) p).coeff z = p.coeff (-z) := by
  change (Finsupp.mapDomain (fun a : ℤ => -a) p.coeff) z = _
  simpa using Finsupp.mapDomain_apply (f := fun a : ℤ => -a) neg_injective p.coeff (-z)

@[simp] theorem revY_coeff (p : Y) (z : ℤ) : (revY p).coeff z = p.coeff (-z) :=
  coeff_neg_dom p z

@[simp] theorem turn_coeff (p : XY) (z : ℤ) :
    (turn p).coeff z = revY (p.coeff (-z)) := by
  change revY (((mapDomainRingHom Y (AddEquiv.neg ℤ).toAddMonoidHom) p).coeff z) = _
  rw [coeff_neg_dom]

@[simp] theorem atXY_turn (p : XY) (x y : ℤ) :
    atXY (turn p) x y = atXY p (-x) (-y) := by simp [atXY]

theorem plane_ext {p q : XY} (h : ∀ i j, atXY p i j = atXY q i j) : p = q :=
  AddMonoidAlgebra.ext (Finsupp.ext fun i =>
    AddMonoidAlgebra.ext (Finsupp.ext fun j => h i j))

@[simp] theorem revY_revY (p : Y) : revY (revY p) = p := by
  apply AddMonoidAlgebra.ext
  ext i
  simp

@[simp] theorem turn_turn (p : XY) : turn (turn p) = p := by
  apply plane_ext
  intro x y
  simp

@[simp] theorem revY_single (i z : ℤ) :
    revY (single i z) = single (-i) z := by
  simp [revY]

@[simp] theorem turn_single (i : ℤ) (p : Y) :
    turn (single i p) = single (-i) (revY p) := by
  simp [turn]

@[simp] theorem liftY_apply (p : Y) : liftY p = single 0 p := rfl

@[simp] theorem dot_at (x y b u v : ℤ) :
    atXY (dot x y b) u v = if x = u ∧ y = v then b else 0 := by
  by_cases h : x = u <;> simp [dot,atXY,Finsupp.single_apply,h]
end Diffraction.General
