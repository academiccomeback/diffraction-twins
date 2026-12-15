import Diffraction.Enumeration.Lag
import Diffraction.Atlas.Ops

/-! Pack adjacent bit columns into blocks for simultaneous graph checks.
The rows of one block are assignments. Each shift by one lattice site is
therefore a shift by the number of rows in one block. -/
set_option autoImplicit false
namespace Diffraction.Enumeration.Matrix.Packed
open Manifest

def push (w x y : ℕ) := (x &&& ones w) ||| (y <<< w)

def pack (w : ℕ) : Image → ℕ
  | [] => 0
  | x :: xs => push w (x.getD 0) (pack w xs)

def tile (w : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,x => push w (if x &&& 1 == 1 then ones w else 0) (tile w n (x >>> 1))

def spread (w : ℕ) (s : Shape) (m : ℕ) : ℕ :=
  let board := tile w s.volume (Atlas.board s)
  let hx := Atlas.advance w (board ^^^ tile w s.volume (Atlas.loX s))
    (board ^^^ tile w s.volume (Atlas.hiX s)) m
  let hy := Atlas.advance (w*s.width) (board ^^^ tile w s.volume (Atlas.loY s))
    (board ^^^ tile w s.volume (Atlas.hiY s)) m
  let hz := Atlas.advance (w*(s.width*s.height)) board board m
  m ||| hx ||| hy ||| hz

def next (w : ℕ) (s : Shape) (m p : ℕ) := p ||| (m &&& spread w s p)

def flood (w : ℕ) (s : Shape) (m : ℕ) : ℕ → ℕ → ℕ
  | 0,p => p
  | n+1,p =>
    let q := next w s m p
    if q == p then p else flood w s m n q

def start (w : ℕ) (s : Shape) (m : ℕ) :=
  flood w s m s.volume (m &&& tile w s.volume (Atlas.loX s))

def paid (w : ℕ) (s : Shape) (m : ℕ) :=
  flood w s m s.volume (tile w s.volume (Atlas.loX s) ||| spread w s (start w s m))

def join (w : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,p => p ||| join w n (p >>> w)

def right (w : ℕ) (s : Shape) (p : ℕ) :=
  join w s.volume (p &&& tile w s.volume (Atlas.hiX s))

def cross (w : ℕ) (s : Shape) (m : ℕ) := right w s (start w s m)
def repair (w : ℕ) (s : Shape) (m : ℕ) := right w s (paid w s m)

def omitCell (w m i : ℕ) :=
  m ^^^ (m &&& (ones w <<< (w*i)))

def intact (w : ℕ) (s : Shape) (m a : ℕ) : List ℕ → ℕ
  | [] => a
  | i :: rest =>
    if a == 0 then 0 else
    if i < s.volume then intact w s m (a &&& cross w s (omitCell w m i)) rest
    else intact w s m a rest

def screen (w : ℕ) (s : Shape) (a b : Image) (active : ℕ) (cuts : List ℕ) : ℕ :=
  let failed := active &&& repair w s (pack w b)
  let remain := active ^^^ failed
  if remain == 0 then 0 else
    let m := pack w a
    intact w s m (remain &&& cross w s m) cuts

end Diffraction.Enumeration.Matrix.Packed
