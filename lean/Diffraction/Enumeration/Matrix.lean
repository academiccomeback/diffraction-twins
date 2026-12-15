import Diffraction.Enumeration.Manifest

/-! Packed truth tables. Each bit of a column is an independent assignment.
A zero in the live column discards an assignment. The optional compaction
pass moves surviving rows without changing the values in those rows. -/
set_option autoImplicit false
namespace Diffraction.Enumeration.Matrix

def ones (n : ℕ) := (1 <<< n) - 1

abbrev Cols := List (ℕ × ℕ)

structure Table where
  width : ℕ
  live : ℕ
  cols : Cols
  deriving Repr

def seed (keys : List ℕ) (n : ℕ) : Cols :=
  match keys with
  | [] => []
  | k :: tail => (k,n &&& 1) :: seed tail (n >>> 1)

def root (keys : List ℕ) (n : ℕ) : Table := ⟨1,1,seed keys n⟩

def lookup (cols : Cols) (k : ℕ) : Option ℕ :=
  match cols with
  | [] => none
  | (l,x) :: tail => if k == l then some x else lookup tail k

def keep (f : Table) (q : ℕ) : Table := { f with live := f.live &&& q }

def drop (f : Table) (q : ℕ) : Table := { f with live := f.live ^^^ (f.live &&& q) }

def twice (n x : ℕ) := (x &&& ones n) ||| (x <<< n)

def add (f : Table) (k : ℕ) : Table :=
  ⟨2*f.width,twice f.width f.live,
    (k,f.live <<< f.width) :: f.cols.map (fun p => (p.1,twice f.width p.2))⟩

def expand (f : Table) (keys : List ℕ) : Table := keys.foldl add f

/-- Shift selected live rows to smaller indices after checking that no
row falls off the end and no two live rows collide. -/
def slide (f : Table) (mark dist : ℕ) : Table :=
  let moving := f.live &&& mark
  if moving == 0 then f else
  let staying := f.live ^^^ moving
  let target := moving >>> dist
  if (moving &&& ones dist) == 0 && (target &&& staying) == 0 then
    ⟨f.width,staying ||| target,
      f.cols.map fun p => (p.1,(p.2 &&& staying) ||| ((p.2 &&& moving) >>> dist))⟩
  else f

def prefixXor (n x : ℕ) : ℕ :=
  match n with
  | 0 => x
  | k+1 => let a := prefixXor k x; a ^^^ (a <<< (1 <<< k))

def squeeze (height fuel step holes : ℕ) (f : Table) : Table :=
  match fuel with
  | 0 => f
  | k+1 =>
    if holes == 0 then f else
    let marks := prefixXor height holes
    let next := holes ^^^ (holes &&& marks)
    squeeze height k (step+1) next (slide f marks (1 <<< step))

def extent (height x : ℕ) : ℕ :=
  match height with
  | 0 => if x == 0 then 0 else 1
  | k+1 => let t := 1 <<< k
           let y := x >>> t
           if y == 0 then extent k x else t + extent k y

def trim (height : ℕ) (f : Table) : Table :=
  let n := extent height f.live
  if (f.live >>> n) == 0 then { f with width := n } else f

def compact (f : Table) : Table :=
  if f.live == 0 then { f with width := 0 } else
  let h := Nat.log2 f.width + 1
  trim h (squeeze h h 0 ((ones f.width ^^^ f.live) <<< 1) f)

end Diffraction.Enumeration.Matrix
