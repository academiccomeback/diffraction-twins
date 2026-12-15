import Diffraction.Enumeration.Manifest

set_option autoImplicit false
namespace Diffraction.Atlas
open Enumeration.Manifest


/-! Small bit operations for finite, nonperiodic boxes. No arithmetic modulo the
width is used in crossing. The masks suppress false row or layer neighbors.
The graph semantics are checked on the individual columns of each operation. -/

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

def row (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n ||| row f n

def bit (i : ℕ) := (1:ℕ) <<< i

def marks (n : ℕ) (f : ℕ → Bool) := row (fun i => if f i then bit i else 0) n

def board (s : Shape) := bit s.volume - 1

def loX (s : Shape) := marks s.volume fun i => i % s.width == 0
def hiX (s : Shape) := marks s.volume fun i => i % s.width + 1 == s.width
def loY (s : Shape) := marks s.volume fun i => i / s.width % s.height == 0
def hiY (s : Shape) := marks s.volume fun i => i / s.width % s.height + 1 == s.height
def loZ (s : Shape) := marks s.volume fun i => i / (s.width*s.height) == 0
def hiZ (s : Shape) := marks s.volume fun i => i / (s.width*s.height) + 1 == s.depth

inductive Rule where
  | face | xy | xz | corner
  deriving DecidableEq, Repr

open Rule

def advance (k before after m : ℕ) :=
  ((m <<< k) &&& before) ||| ((m >>> k) &&& after)

def horiz (s : Shape) :=
  advance 1 (board s ^^^ loX s) (board s ^^^ hiX s)
def vert (s : Shape) :=
  advance s.width (board s ^^^ loY s) (board s ^^^ hiY s)
def layer (s : Shape) :=
  advance (s.width*s.height) (board s) (board s)

def grow (s : Shape) (r : Rule) (m : ℕ) : ℕ :=
  let a := m ||| horiz s m
  match r with
  | .face => a ||| vert s m ||| layer s m
  | .xy => a ||| vert s m
  | .xz => a ||| layer s m
  | .corner =>
    let b := a ||| vert s a
    b ||| layer s b

def dist (i j : ℕ) := i-j + (j-i)

def neighbor (s : Shape) (r : Rule) (i j : ℕ) : Bool :=
  let x := dist (i % s.width) (j % s.width)
  let y := dist (i / s.width % s.height) (j / s.width % s.height)
  let z := dist (i / (s.width*s.height)) (j / (s.width*s.height))
  match r with
  | .face => decide (x+y+z ≤ 1)
  | .xy => decide (x+y+z ≤ 1 ∧ z = 0)
  | .xz => decide (x+y+z ≤ 1 ∧ y = 0)
  | .corner => decide (x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1)

def graphOK (s : Shape) (r : Rule) : Bool :=
  every (fun i => grow s r (bit i) == marks s.volume (neighbor s r i)) s.volume

def graphs (s : Shape) : Bool :=
  graphOK s face && graphOK s xy && graphOK s xz && graphOK s corner

def visit (s : Shape) (r : Rule) (m p : ℕ) := p ||| (m &&& grow s r p)

def flood (s : Shape) (r : Rule) (m : ℕ) : ℕ → ℕ → ℕ
  | 0, p => p
  | n+1, p =>
    let q := visit s r m p
    if q == p then p else flood s r m n q

def live (s : Shape) (r : Rule) (m : ℕ) : ℕ :=
  flood s r m s.volume (m &&& loX s)

def test (s : Shape) (r : Rule) (m : ℕ) :=
  (live s r m &&& hiX s) != 0

/-- Vertices reachable with up to k additions, including possible use
of empty start or end contacts. -/
def layers (s : Shape) (r : Rule) (m : ℕ) : ℕ → ℕ
  | 0 => live s r m
  | k+1 => flood s r m s.volume (loX s ||| grow s r (layers s r m k))

def can (s : Shape) (r : Rule) (m k : ℕ) :=
  (layers s r m k &&& hiX s) != 0

def sameEnds (s : Shape) (a b : ℕ) :=
  ((a ^^^ b) &&& (loX s ||| hiX s)) == 0

def tight (s : Shape) (m : ℕ) :=
  [loX s,hiX s,loY s,hiY s,loZ s,hiZ s].all (fun e => (m &&& e) != 0)

def positive (s : Shape) := decide (0 < s.width ∧ 0 < s.height ∧ 0 < s.depth)

end Diffraction.Atlas
