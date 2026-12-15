import Diffraction.Enumeration.Products

/-! Early rejection tests. An unknown site is treated optimistically
when checking necessary lower bounds for the two electrical margins. -/
set_option autoImplicit false
namespace Diffraction.Enumeration.Matrix
open Manifest

def seam (s : Shape) (a : Image) (base x : ℕ) : ℕ :=
  seenTwice 0 ((List.range (s.height*s.depth)).map fun t =>
    let i := x+s.width*t
    readOr a i base &&& readOr a (i+1) base)

def seams (s : Shape) (a : Image) (base : ℕ) : ℕ :=
  interBits base ((List.range (s.width-1)).map (seam s a base))

def holes (s : Shape) (b : Image) (base t : ℕ) : ℕ :=
  seenTwice 0 ((List.range s.width).map fun x =>
    base ^^^ readOr b (x+s.width*t) 0)

def blanks (s : Shape) (b : Image) (base : ℕ) : ℕ :=
  interBits base ((List.range (s.height*s.depth)).map (holes s b base))

def edgeBits (s : Shape) (i : Fin 3) (high : Bool) : List ℕ :=
  (List.range s.volume).filter fun j =>
    let c := side (locate s j) i
    if high then c+1 == side s i else c == 0

def someBits (f : Table) (idx : ℕ → ℕ) (keys : List ℕ) : ℕ :=
  unionBits (keys.map fun j => (byKey f.cols (idx j)).getD f.live)

def frontiers (f : Table) (u v : Shape) : ℕ :=
  interBits f.live ([0,1,2].map fun i =>
    let a := someBits f id (edgeBits u i false)
    let b := someBits f id (edgeBits u i true)
    let c := someBits f (second u v) (edgeBits v i false)
    let d := if i == 0 then 0 else someBits f (second u v) (edgeBits v i true)
    a &&& b &&& (c ||| d))

def different (f : Table) (s : Shape) (idx : ℕ → ℕ) : ℕ :=
  unionBits ((List.range s.volume).map fun j =>
    match byKey f.cols (idx j), byKey f.cols (idx (flip s j)) with
    | some x,some y => x ^^^ y
    | _,_ => f.live)

def orientation (f : Table) (u v : Shape) : ℕ :=
  different f u id &&& different f v (second u v)

end Diffraction.Enumeration.Matrix
