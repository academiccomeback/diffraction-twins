import Diffraction.Optics.Words

set_option autoImplicit false
namespace Diffraction.Sparse
open Atlas Optics
open Enumeration.Manifest


/-! A certificate of distinct projected products for the remaining
three-edit rows. A word consists of three 7-bit positions and one
source selector. Padding positions outside the box have no effect. -/

def projection (n a : ℕ) := a * rev n a

def fromSide (x : Entry) (f : Bool) := if f then x.b else x.a
def selector (u : ℕ) := u >>> 21 != 0

def toggle (n a i : ℕ) := if i < n then a ^^^ bit i else a
def mirrored (n a i : ℕ) := if i < n then a ^^^ bit (n-1-i) else a

def edit (step : ℕ → ℕ → ℕ) (a u : ℕ) :=
  step (step (step a (u &&& 127)) ((u >>> 7) &&& 127)) ((u >>> 14) &&& 127)

def post (x : Entry) (u : ℕ) := edit (toggle x.s.volume) (fromSide x (selector u)) u

def code (x : Entry) (u : ℕ) :=
  let n := x.s.volume
  post x u * edit (mirrored n) (if selector u then rev n x.b else rev n x.a) u

def verify (x : Entry) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, lo, hi => decide (lo ≤ hi)
  | n+1, u, lo, hi =>
    let k := code x (u &&& 4194303)
    decide (lo ≤ k) && verify x n (u >>> 22) (k+1) hi

inductive Catalog (x : Entry) : ℕ → ℕ → ℕ → Prop where
  | leaf {n lo hi : ℕ} (u : ℕ) (test : verify x n u lo hi = true) : Catalog x n lo hi
  | merge {a b lo mi hi : ℕ} (l : Catalog x a lo mi) (r : Catalog x b mi hi) :
      Catalog x (a+b) lo hi

end Diffraction.Sparse
