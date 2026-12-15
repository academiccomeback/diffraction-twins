import Diffraction.Atlas.Ops

set_option autoImplicit false
namespace Diffraction.Atlas
open Enumeration.Manifest


/-! A single integer product stores every ordered lag count. A padded x-major
index labels the lag relative to its most negative possible displacement.
The subsequent proof rules out carries between seven-bit digits. -/

def pad (s : Shape) : Shape := ⟨2*s.width-1,2*s.height-1,2*s.depth-1⟩

def place (s : Shape) (back : Bool) (i : ℕ) :=
  let x := i%s.width
  let y := i/s.width%s.height
  let z := i/(s.width*s.height)
  let w := (pad s).width
  let h := (pad s).height
  if back then s.width-1-x + w*(s.height-1-y + h*(s.depth-1-z)) else x+w*(y+h*z)

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

def mass (n m : ℕ) := total (fun i => (m >>> i) &&& 1) n

def lump (s : Shape) (back : Bool) (m : ℕ) :=
  total (fun i => if m.testBit i then bit (7*place s back i) else 0) s.volume

def history (s : Shape) (m : ℕ) := lump s false m * lump s true m

def digit (n i : ℕ) := (n >>> (7*i)) &&& 127

def used (s : Shape) (x : ℕ) :=
  total (fun i => if digit x i == 0 then 0 else 1) (pad s).volume

def samePower (s : Shape) (a b : ℕ) := history s a == history s b

def electrical (s : Shape) (a b : ℕ) :=
  test s .face a && !(test s .face b)
def keeps (s : Shape) (a b : ℕ) :=
  sameEnds s a b && electrical s a b

def exactAt (s : Shape) (r : Rule) (a k : ℕ) :=
  can s r a k && ((k == 0) || !(can s r a (k-1)))

def liveTwo (s : Shape) (a u : ℕ) :=
  test s .face (a &&& u) && test s .face (a &&& (board s ^^^ u))

def sever (s : Shape) (a e : ℕ) :=
  (mass s.volume e == 2) && (a &&& e == e) && !(test s .face (a ^^^ e))

def repair (s : Shape) (b e : ℕ) :=
  (mass s.volume e == 2) && (b &&& e == 0) && test s .face (b ||| e)

structure Entry where
  id : ℕ
  s : Shape
  a : ℕ
  b : ℕ
  path : ℕ
  cut : ℕ
  bridge : ℕ
  sites : ℕ
  changes : ℕ
  lags : ℕ
  xy : ℕ
  xz : ℕ
  corners : Bool
  cornerSafe : Bool
  orbit : ℕ
  deriving DecidableEq, Repr

def Entry.evidence (x : Entry) :=
  let s := x.s
  positive s && (s.volume < 128) &&
    (x.a ≤ board s) && (x.b ≤ board s) &&
    tight s (x.a ||| x.b) && sameEnds s x.a x.b &&
    samePower s x.a x.b && (mass s.volume x.a == x.sites) &&
    (mass s.volume (x.a ^^^ x.b) == x.changes) && (used s (history s x.a) == x.lags) &&
    liveTwo s x.a x.path && sever s x.a x.cut &&
    !(can s .face x.b 1) && repair s x.b x.bridge &&
    exactAt s .xy x.a x.xy && exactAt s .xz x.a x.xz &&
    (test s .corner x.b == x.corners) && (!(can s .corner x.b 1) == x.cornerSafe)

end Diffraction.Atlas
