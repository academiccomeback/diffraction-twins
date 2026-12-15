import Diffraction.Atlas.Data
import Diffraction.Atlas.Entries
import Mathlib.Data.List.Dedup

set_option autoImplicit false
namespace Diffraction.Atlas
open Enumeration.Manifest


/-! Code 4*fx + 2*fy + fz + 8*t applies the three possible reflections.
An optional exchange of y and z is permitted only at equal dimensions.
The code maps output positions back to input positions. -/

abbrev Pair := ℕ × ℕ

def sym (s : Shape) := if s.height = s.depth then 16 else 8
def offset (k : ℕ) (f : Bool) (x : ℕ) := if f then k-1-x else x

def permute (s : Shape) (g i : ℕ) : ℕ :=
  let u := offset s.width (g.testBit 2) (i%s.width)
  let v := offset s.height (g.testBit 1) (i/s.width%s.height)
  let w := offset s.depth (g.testBit 0) (i/(s.width*s.height))
  if g.testBit 3 then u+s.width*(w+s.height*v) else u+s.width*(v+s.height*w)

def change (s : Shape) (g a : ℕ) :=
  marks s.volume fun i => a.testBit (permute s g i)

def oriented (x : Entry) (g : ℕ) : Pair :=
  (change x.s g x.a, change x.s g x.b)

def forms (x : Entry) : List Pair :=
  ((List.range (sym x.s)).map (oriented x)).dedup

def forShape (s : Shape) := entries.filter (fun x => x.s == s)
def variants (s : Shape) := (forShape s).flatMap forms

def lex (x y : Pair) : Bool := decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2))

def inOrder : List Pair → Bool
  | a :: b :: t => lex a b && inOrder (b :: t)
  | _ => true

/-- A bounded merge. Even a cutoff leaves a permutation.
The sorted result is checked separately against the published list. -/
def mix : ℕ → List Pair → List Pair → List Pair
  | 0, a, b => a ++ b
  | _+1, [], b => b
  | _+1, a, [] => a
  | n+1, a::l, b::t =>
    if lex a b then a :: mix n l (b::t) else b :: mix n (a::l) t

def arrange : ℕ → List Pair → List Pair
  | 0, l => l
  | _+1, [] => []
  | _+1, [a] => [a]
  | n+1, a::b::t =>
    let l := a::b::t
    let k := l.length / 2
    mix 1024 (arrange n (l.take k)) (arrange n (l.drop k))

def ordered (s : Shape) := arrange 11 (variants s)

def check (s : Shape) : Bool :=
  inOrder (atlas s) && (ordered s == atlas s) &&
    (forShape s).all (fun x => (forms x).length == x.orbit)


end Diffraction.Atlas
