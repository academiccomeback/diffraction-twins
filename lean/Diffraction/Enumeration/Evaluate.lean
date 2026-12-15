import Diffraction.Enumeration.Screen
import Diffraction.Enumeration.Packed
import Diffraction.Atlas.Data

/-! A schedule chooses which free bits to expand, which necessary tests
to run, and when to compact a table. No schedule is presumed complete.
At exit a live table must define both masks in full. -/
set_option autoImplicit false
namespace Diffraction.Enumeration.Matrix
open Manifest

structure Step where
  keys : List ℕ
  flags : ℕ
  bits : ℕ
  checks : List ℕ
  deriving Repr

structure Plan where
  steps : List Step
  cuts : List ℕ
  deriving Repr

def estimate (s u v : Shape) (t : Polys) (st : Step) (f : Table) : Table :=
  let c := if st.flags.testBit 0 then f.live &&& frontiers f u v else f.live
  let d := if st.flags.testBit 1 then c &&& orientation f u v else c
  let a := draw f u v false t
  let b := draw f u v true t
  let l := if st.flags.testBit 2 then d &&& seams s a f.live else d
  let m := if st.flags.testBit 3 then l &&& blanks s b f.live else l
  let g := drop { f with live := m } (lags s u v a b st.bits st.checks)
  if st.flags.testBit 4 then compact g else g

def prefixKeys (p : Plan) (n : ℕ) := ((p.steps.flatMap Step.keys).take n).reverse

def process (s u v : Shape) (t : Polys) : List Step → ℕ → Table → Table
  | [],_,f => f
  | st :: tail,n,f =>
    if f.live == 0 then f else
    process s u v t tail (n-st.keys.length)
      (estimate s u v t st (expand f (st.keys.drop n)))

def fetch (n w r x : ℕ) :=
  Atlas.marks n fun i => x.testBit (r + w*i)

def allowed (s : Shape) (w a b r : ℕ) :=
  (Atlas.atlas s).contains (fetch s.volume w r a,fetch s.volume w r b)

/-- Skip empty subtrees of the surviving rows. -/
def every (ok : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0,base,x => x == 0 || ok base
  | n+1,base,x =>
    if x == 0 then true else
    let d := 1 <<< n
    every ok n base (x &&& ones d) && every ok n (base+d) (x >>> d)

def conclude (s u v : Shape) (t : Polys) (cuts : List ℕ) (f : Table) : Bool :=
  if f.live == 0 then true else
  let a := draw f u v false t
  let b := draw f u v true t
  a.all Option.isSome && b.all Option.isSome &&
    let rem := Packed.screen f.width s a b f.live cuts
    every (allowed s f.width (Packed.pack f.width a) (Packed.pack f.width b))
      (Nat.log2 f.width+1) 0 rem

def evaluate (s v : Shape) (p : Plan) (n j : ℕ) : Bool :=
  let u := other s v
  let t := polynomials s u v
  let f := process s u v t p.steps n (root (prefixKeys p n) j)
  conclude s u v t p.cuts f

end Diffraction.Enumeration.Matrix
