import Diffraction.Recovery.GridCheck

/-!
# Exact residuals on a cell-centered finite volume grid

The potentials are stored in units of `2⁻⁶⁰`. The common denominator
`d*(d+1)` clears all face conductances at material contrast `d`.
Each node contributes its full residual and the energy of its left
and upper faces. A node on the right electrode also pays for that face.
-/

set_option autoImplicit false
namespace Diffraction.Volume.Check
open Diffraction.Continuum.Check (square)

structure Design where
  width : Nat
  height : Nat
  mesh : Nat
  mask : Nat
  den : Nat

def scale : Nat := 1152921504606846976
def base : Nat := 2305843009213693952

namespace Design

def cols (t : Design) := t.width * t.mesh
def rows (t : Design) := t.height * t.mesh
def factor (t : Design) := t.den * (t.den+1)

def occupied (t : Design) (i j : Nat) : Bool :=
  t.mask.testBit ((j/t.mesh)*t.width + i/t.mesh)

def coeff (t : Design) (b : Bool) : Nat := if b then t.factor else t.den+1

def link (t : Design) (a b : Bool) : Nat :=
  if a == b then t.coeff a else 2*t.den

def horiz (t : Design) (k j : Nat) : Nat :=
  if k == 0 then 2*t.coeff (t.occupied 0 j)
  else if k == t.cols then 2*t.coeff (t.occupied (k-1) j)
  else t.link (t.occupied (k-1) j) (t.occupied k j)

def vert (t : Design) (i k : Nat) : Nat :=
  if k == 0 || k == t.rows then 0
  else t.link (t.occupied i (k-1)) (t.occupied i k)

def node (t : Design) (residual : Bool) (i j l x r p q : Nat) : Nat :=
  let a := t.horiz i j
  let b := t.horiz (i+1) j
  let c := t.vert i j
  let d := t.vert i (j+1)
  if residual then
    square ((a+b+c+d)*x) (a*l + b*r + c*p + d*q)
  else
    a*square x l + c*square x p + if i+1 == t.cols then b*square r x else 0

def row (t : Design) (residual : Bool) (j : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_ => 0
  | i+1,p,x,q,r =>
    let y := x/base
    let l := if i == 0 then 0 else y%base
    t.node residual i j l (x%base) r (p%base) (q%base) +
      row t residual j i (p/base) y (q/base) (x%base)

def total (t : Design) (residual : Bool) (j p x q : Nat) :=
  t.row residual j t.cols p x q scale

end Design

/-- Adjacent strips share both rows needed by the five-point stencil. -/
inductive Strip (t : Design) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | leaf {j p x q e r : Nat}
      (he : t.total false j p x q = e) (hr : t.total true j p x q = r) :
      Strip t j (j+1) p x x q e r
  | join {a b c p x q y s z e r f t' : Nat}
      (l : Strip t a b p x q y e r) (u : Strip t b c q y s z f t') :
      Strip t a c p x s z (e+f) (r+t')

def Certified (t : Design) (e r : Nat) : Prop :=
  ∃ p x q y, Strip t 0 t.rows p x q y e r

end Diffraction.Volume.Check

