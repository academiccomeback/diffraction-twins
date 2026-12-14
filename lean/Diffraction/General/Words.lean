import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! Common definitions for the arbitrary-budget theorem. The outer variable is
the column. Each coefficient is a Laurent polynomial in the row variable. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open Finset
abbrev Y := AddMonoidAlgebra ℤ ℤ
abbrev XY := AddMonoidAlgebra Y ℤ
abbrev Word (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def Columns (a : XY) := a.coeff.support
def weight (a : Y) : ℕ := ∑ j ∈ a.coeff.support, (a.coeff j).natAbs
def Ends (d : Word n) (b : Bool) : Prop :=
  ∀ i : Fin n, i.val = 0 ∨ i.val + 1 = n → d i = b

def vert (s : Word n) : Y :=
  ∑ i : Fin n, if s i then AddMonoidAlgebra.single (9*(i.val : ℤ)+3) 1 else 0
def vertR (s : Word n) : Y :=
  ∑ i : Fin n, if s i then AddMonoidAlgebra.single (-(9*(i.val : ℤ)+3)) 1 else 0
def horiz (d : Word n) : XY :=
  ∑ i : Fin n, AddMonoidAlgebra.single (12*(i.val : ℤ))
    (1 + if d i then AddMonoidAlgebra.single 3 1 else 0 : Y)
def horizR (d : Word n) : XY :=
  ∑ i : Fin n, AddMonoidAlgebra.single (12*(i.rev.val : ℤ))
    (1 + if d i then AddMonoidAlgebra.single (-3) 1 else 0 : Y)

def HGood (k : ℕ) (d : Word n) : Prop :=
  ∀ u v : XY, (u ≠ 0 ∨ v ≠ 0) →
    (Columns u).card + (Columns v).card ≤ 24*k →
    (∀ i ∈ Columns u, -11 ≤ i ∧ i ≤ 12*(n:ℤ)-1) →
    (∀ i ∈ Columns v, -11 ≤ i ∧ i ≤ 12*(n:ℤ)-1) →
    k < (Columns (horizR d*u + horiz d*v)).card

def VGood (k : ℕ) (s : Word n) : Prop :=
  ∀ f g : Y, (f ≠ 0 ∨ g ≠ 0) →
    weight f + weight g ≤ 24*k →
    (∀ i ∈ f.coeff.support, -10*(n:ℤ) ≤ i ∧ i ≤ 10*(n:ℤ)) →
    (∀ i ∈ g.coeff.support, -10*(n:ℤ) ≤ i ∧ i ≤ 10*(n:ℤ)) →
    4*k < weight (vertR s*f + vert s*g)

end Diffraction.General
