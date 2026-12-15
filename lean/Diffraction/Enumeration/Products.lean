import Diffraction.Enumeration.Counters

/-! Packed convolution over the field of two elements. The last
electrode face of the reversed factor is read from its reflected first
face. Unassigned inputs can leave an output cell undetermined. -/
set_option autoImplicit false
namespace Diffraction.Enumeration.Matrix
open Manifest

def locate (s : Shape) (i : ℕ) : Shape :=
  ⟨i % s.width, i / s.width % s.height, i / (s.width*s.height)⟩

def place (s p : Shape) := p.width + s.width * (p.height + s.height * p.depth)

def flip (s : Shape) (i : ℕ) := s.volume - 1 - i

def other (s v : Shape) : Shape :=
  ⟨s.width+1-v.width,s.height+1-v.height,s.depth+1-v.depth⟩

def second (u v : Shape) (i : ℕ) :=
  u.volume + (if i % v.width + 1 == v.width then flip v i else i)

def fits (p s : Shape) : Bool :=
  p.width < s.width && p.height < s.height && p.depth < s.depth

def sub (p q : Shape) : Shape :=
  ⟨p.width-q.width,p.height-q.height,p.depth-q.depth⟩

def lower (q p : Shape) : Bool :=
  q.width ≤ p.width && q.height ≤ p.height && q.depth ≤ p.depth

abbrev Terms := List (ℕ × ℕ)
abbrev Polys := List Terms
abbrev Image := List (Option ℕ)

def matchTerm (u v p : Shape) (i : ℕ) : Option (ℕ × ℕ) :=
  let q := locate u i
  let r := sub p q
  if lower q p && fits r v then some (i,place v r) else none

def terms (u v p : Shape) : Terms :=
  (List.range u.volume).filterMap (matchTerm u v p)

def polynomials (s u v : Shape) : Polys :=
  (List.range s.volume).map (fun i => terms u v (locate s i))

/-- Force the index before table lookup so distinct occurrences of the
same input share a kernel reduction. -/
def byKey (cols : Cols) : ℕ → Option ℕ
  | 0 => lookup cols 0
  | k+1 => lookup cols (k+1)

def dot (cols : Cols) (u v : Shape) (back : Bool) : Terms → Option ℕ
  | [] => some 0
  | (i,j) :: next =>
    match byKey cols i with
    | none => none
    | some a =>
      match byKey cols (second u v (if back then flip v j else j)) with
      | none => none
      | some b =>
        match dot cols u v back next with
        | none => none
        | some t => some ((a &&& b) ^^^ t)

def draw (f : Table) (u v : Shape) (back : Bool) (t : Polys) : Image :=
  t.map (dot f.cols u v back)

def peek (a : Image) : ℕ → Option ℕ
  | 0 => a[0]?.join
  | i+1 => a[i+1]?.join

def readOr (a : Image) (i d : ℕ) := (peek a i).getD d

end Diffraction.Enumeration.Matrix
