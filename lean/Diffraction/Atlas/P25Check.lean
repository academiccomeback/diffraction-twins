import Diffraction.Atlas.P25Hamming
import Diffraction.Enumeration.Sound

/-! A schedule expands variables of the two parity factors. Each step
may test the electrode and reversal conditions, lower bounds on edit
counts, and a list of signed section lags. At exit a complete mask pair
is required for every surviving assignment. Every surviving pair must be either the
original pair or one of a short list of explicit exceptions. -/
set_option autoImplicit false
namespace Diffraction.Atlas.P25
open Enumeration Enumeration.Manifest Enumeration.Grid Enumeration.Matrix

def ends (f : Table) (u v : Shape) : ℕ :=
  (someBits f id (edgeBits u 0 false) |||
    someBits f id (edgeBits u 0 true)) &&&
  someBits f (second u v) (edgeBits v 0 false) &&&
  orientation f u v

def sift (x : Entry) (k : ℕ) (u v : Shape) (t : Polys) (st : Step) (f : Table) : Table :=
  let d := if st.flags.testBit 0 then f.live &&& ends f u v else f.live
  let a := draw f u v false t
  let b := draw f u v true t
  let e := if st.flags.testBit 1 then
      excess x.s.volume k a x.a d ||| excess x.s.volume k b x.b d
    else 0
  let g := drop { f with live := d } (e ||| Matrix.lags x.s u v a b st.bits st.checks)
  if st.flags.testBit 2 then compact g else g

def scan (x : Entry) (k : ℕ) (u v : Shape) (t : Polys) : List Step → ℕ → Table → Table
  | [],_,f => f
  | st :: tail,n,f =>
    if f.live == 0 then f else
    scan x k u v t tail (n-st.keys.length)
      (sift x k u v t st (expand f (st.keys.drop n)))

def extra82 : List (ℕ × ℕ) :=
  [(1089763032856868744270,2106892010295367157980),
   (471653010048053962310,907565451568878765260)]

def extra146 : List (ℕ × ℕ) :=
  [(169973533461770529990,619612947059338767576),
   (169973569195898432734,769492742658329537752),
   (769492715857733610694,619612955992870743262)]

def extra (x : Entry) := if x.id = 82 then extra82 else extra146

def recognized (x : Entry) (w a b r : ℕ) : Bool :=
  let l := fetch x.s.volume w r a
  let m := fetch x.s.volume w r b
  (l == x.a && m == x.b) || (extra x).contains (l,m)

def resolve (x : Entry) (u v : Shape) (t : Polys) (f : Table) : Bool :=
  if f.live == 0 then true else
  let a := draw f u v false t
  let b := draw f u v true t
  a.all Option.isSome && b.all Option.isSome &&
    Matrix.every (recognized x f.width (Packed.pack f.width a) (Packed.pack f.width b))
      (Nat.log2 f.width+1) 0 f.live

def inspect (x : Entry) (k : ℕ) (v : Shape) (p : Plan) (n j : ℕ) : Bool :=
  let u := other x.s v
  let t := polynomials x.s u v
  let f := scan x k u v t p.steps n (root (prefixKeys p n) j)
  resolve x u v t f

end Diffraction.Atlas.P25
