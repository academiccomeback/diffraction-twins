import Diffraction.Enumeration.Products

/-! A lag is supplied as two starting cells and a section mode. A common
factor constant in a coordinate permits the two sections in that coordinate
to be fixed independently. All other coordinates range over the entire
overlap. No claim depends on testing every lag. -/
set_option autoImplicit false
namespace Diffraction.Enumeration.Matrix
open Manifest

def aligned (n a b : ℕ) : Bool := n == 1 || a == 0 || b == 0

def origin (c p q : Shape) : Bool :=
  aligned c.width p.width q.width &&
  aligned c.height p.height q.height &&
  aligned c.depth p.depth q.depth

def countDim (s c p q : ℕ) := if c == 1 then 1 else s - max p q

def spanBox (s c p q : Shape) : Shape :=
  ⟨countDim s.width c.width p.width q.width,
   countDim s.height c.height p.height q.height,
   countDim s.depth c.depth p.depth q.depth⟩

def mirrorId (s : Shape) (back : Bool) (i : ℕ) := if back then flip s i else i

def gather (s : Shape) (a : Image) (back : Bool) (i j : ℕ) :
    List ℕ → Option (List ℕ)
  | [] => some []
  | t :: ts =>
    match peek a (mirrorId s back (i+t)) with
    | none => none
    | some x =>
      match peek a (mirrorId s back (j+t)) with
      | none => none
      | some y =>
        match gather s a back i j ts with
        | none => none
        | some zs => some ((x &&& y) :: zs)

def offsets (s l : Shape) := (List.range l.volume).map fun j => place s (locate l j)

def window (s c : Shape) (a b : Image) (back : Bool) (i j bits : ℕ) : ℕ :=
  let p := locate s i
  let q := locate s j
  if origin c p q then
    let ts := offsets s (spanBox s c p q)
    match gather s a false i j ts with
    | none => 0
    | some xs =>
      match gather s b back i j ts with
      | none => 0
      | some ys => differ bits xs ys
  else 0

/-- In mode 0 no coordinate is fixed. Modes 1 and 2 select sections of
the second and first factors respectively. -/
def lag (s u v : Shape) (a b : Image) (bits addr : ℕ) : ℕ :=
  let i := addr % s.volume
  let j := addr / s.volume % s.volume
  let mode := addr / s.volume / s.volume
  if mode == 0 then window s ⟨0,0,0⟩ a b false i j bits else
  if mode == 1 then window s v a b false i j bits else
    window s u a b true i j bits

def lags (s u v : Shape) (a b : Image) (bits : ℕ) (checks : List ℕ) : ℕ :=
  unionBits (checks.map (lag s u v a b bits))

end Diffraction.Enumeration.Matrix
