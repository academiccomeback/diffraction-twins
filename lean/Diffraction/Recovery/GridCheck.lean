/-!
# A kernel-checkable witness for the archived trial fields

A row is a single natural number containing 33 bits per potential
(including the boundary value 2^32). The rightmost node comes first
in order of increasing significance. The algorithm unfolds one digit
at a time and accumulates exact, unbounded natural-number energies.

The interpretation theorem is in `GridProof`. It proves that an accepted
tree exhibits a field with the prescribed boundary values and energy.
No file-reader or floating-point solver is part of the logical argument.
-/
set_option autoImplicit false
namespace Diffraction.Continuum.Check

structure Design where
  width : Nat
  height : Nat
  mesh : Nat
  mask : Nat
  den : Nat
  dual : Bool

namespace Design

def cols (t : Design) := t.width * t.mesh
def rows (t : Design) := t.height * t.mesh

/-- The input mask has one bit per unit cell before refinement. -/
def occupied (t : Design) (i j : Nat) : Bool :=
  t.mask.testBit (j*t.width+i)

def weight (t : Design) (i j : Nat) : Nat :=
  if t.occupied (i/t.mesh) (j/t.mesh) != t.dual then t.den else 1

end Design

def scale : Nat := 4294967296
def base : Nat := 8589934592

def digit (r n i : Nat) : Nat := (r / base^(n-i)) % base

def square (a b : Nat) := (a-b)*(a-b) + (b-a)*(b-a)
def faces (a b c d : Nat) :=
  square a b + square b d + square d c + square c a

def rowCost (t : Design) (j : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,r,s =>
    let r' := r/base
    let s' := s/base
    t.weight n j * faces (r'%base) (r%base) (s'%base) (s%base) +
      rowCost t j n r' s'

def constantRow (k : Nat) : Nat → Nat → Bool
  | 0,_ => true
  | n+1,r => r%base == k && constantRow k n (r/base)

/-- Every required boundary value is checked against the original nodes. -/
def boundary (t : Design) (j r : Nat) : Bool :=
  if t.dual then
    (j != 0 || constantRow 0 (t.cols+1) r) &&
    (j != t.rows || constantRow scale (t.cols+1) r)
  else
    digit r t.cols 0 == 0 && r%base == scale

def verifyRow (t : Design) (j r s cost : Nat) : Bool :=
  boundary t j r && boundary t (j+1) s && rowCost t j t.cols r s == cost

/-- Adjacent strips share *exactly* the same packed interface row. -/
inductive Strip (t : Design) : Nat → Nat → Nat → Nat → Nat → Prop
  | leaf {j r s c : Nat} (h : verifyRow t j r s c = true) : Strip t j (j+1) r s c
  | join {a b c r s v x y : Nat}
      (l : Strip t a b r s x) (u : Strip t b c s v y) : Strip t a c r v (x+y)

def Certified (t : Design) (cost : Nat) : Prop := ∃ r s, Strip t 0 t.rows r s cost

end Diffraction.Continuum.Check
