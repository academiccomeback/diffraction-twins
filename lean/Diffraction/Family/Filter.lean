import Diffraction.Family.Solver

/-! The filter for binary row solutions checks the projected integer row
counts. Each surviving mask must have the displayed periodic pattern up
to reflection in either coordinate. -/

set_option autoImplicit false
namespace Diffraction.Family.Packed

structure Rows where
  a : ℕ
  c : ℕ
  b : ℕ
  m : ℕ
  e : ℕ
  deriving BEq, ReflBEq, LawfulBEq

def Rows.swap (x : Rows) : Rows := ⟨x.c,x.a,x.e,x.m,x.b⟩
def Rows.rev (w : ℕ) (x : Rows) : Rows := ⟨flip w x.a, flip w x.c, flip w x.b, flip w x.m, flip w x.e⟩

def pattern (g : ℕ) : Rows :=
  let s := (mono (7*g) - 1)/(mono 7 - 1)
  let t := s + mono (7*g)
  ⟨(1+mono 1)*t + mono 4*s,
   mono 1+mono 3+(mono 7+mono 9)*s,
   (1+mono 1+mono 2+mono 3)*t+(mono 4+mono 6)*s,
   1+mono 2+(mono 3+mono 4)*t+(mono 6+mono 7+mono 8)*s,
   mono 3+mono 9*s⟩

def matchRows (w g : ℕ) (x : Rows) :=
  let y := pattern g
  (w == 7*g+5) && ((x == y) || (x.swap == y) || (x.rev w == y) || ((x.rev w).swap == y))

def matchPair (a b c d : ℕ) :=
  ((a == c) && (b == d)) || ((a == d) && (b == c))

def sizes (t w g a c : ℕ) :=
  if t == 2 then true
  else if t == 3 then
    if w == 7*g+5 then matchPair a c (2*g+2) (3*g+2)
    else if g == 6 then matchPair a c 15 16 else matchPair a c 18 20
  else if g == 10 then matchPair a c 25 26 || matchPair a c 27 28
  else matchPair a c 28 30

def rowsTest (t w g : ℕ) : RowTest := fun _ d u v x y =>
  let a := mul x y
  let c := mul (x ^^^ u) (y ^^^ v)
  let na := wt a
  let nc := wt c
  if sizes t w g na nc then
    let z := flip (d+1) y
    let z' := flip (d+1) (y ^^^ v)
    let b := mul x z'
    let e := mul (x ^^^ u) z
    let m := mul x z ^^^ mul (x ^^^ u) z'
    if (v % 2 == (v >>> (8*d)) % 2) && (na*nc == wt b * wt e) && (wt b+wt e == w) && (wt m == na+nc) then
      matchRows w g ⟨a,c,b,m,e⟩
    else true
  else true

def testWidth (t d e u v g w : ℕ) :=
  if d+e < w then joint (rowsTest t w g) d e (w-1-(d+e)) (mask w) u v else true

/-- If the odd-column polynomial is binomial then the corresponding
polynomial on the full-row side satisfies a cyclic period condition. -/
def clash (d w p : ℕ) :=
  let z := p ^^^ (p <<< (8*w))
  let q := (z >>> (8*d)) ^^^ (z >>> (16*d)) ^^^ (z >>> (24*d))
  let r := z ^^^ q ^^^ (q <<< (8*d))
  bounded 84 q && (0 < r) && (r < mono d)

def cycleTest (d w p : ℕ) := if d < w then clash d w p else true

def testFactors (t : ℕ) : Test := fun d e u v =>
  let n := wt (mul u v)
  let g := (n-t)/4
  if (0 < g) && (g ≤ 11) && (n == 4*g+t) then
    let k := testWidth t d e u v g
    if t == 2 then
      let h := fun w => cycleTest (d+e) w (mul u v)
      h (7*g+2) && h (7*g+3) && h (7*g+4) && h (7*g+5)
    else if t == 3 then k (7*g+5) && (if (g == 6 || g == 7) then k (7*g+4) else true)
    else if (g == 10 || g == 11) then k (7*g+5) else true
  else true

