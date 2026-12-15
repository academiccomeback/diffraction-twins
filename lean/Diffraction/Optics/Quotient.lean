import Diffraction.Optics.Reconstruct

set_option autoImplicit false
namespace Diffraction.Optics
open Atlas
open Enumeration.Manifest


/-! The outer cross term, read at base two, is one integer equation
c * rev(a) = d * rev(b). After removing the gcd the two unknown
layers have a common multiplier. Its low bits determine the low bits
of both layers. Prune by both remaining edit budgets. -/

def thin : ℕ → ℕ → Bool
  | 0, u => u == 0
  | k+1, u => u == 0 || thin k (u &&& (u-1))

def seek (f : Consumer) (r s x y top : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, t, _, _ => f (r*t) (s*t)
  | n+1, i, t, k, l =>
    let step := bit i
    if top < step then
      let c := r*t
      let d := s*t
      !thin k ((c ^^^ x) >>> i) || !thin l ((d ^^^ y) >>> i) || f c d
    else
      let go := fun a =>
        let u := (((r*a) ^^^ x) >>> i) &&& 1
        let v := (((s*a) ^^^ y) >>> i) &&& 1
        u > k || v > l || seek f r s x y top n (i+1) a (k-u) (l-v)
      go t && (t+step > top || go (t+step))

def solve (f : Consumer) (n a b x y k l width first : ℕ) :=
  let p := rev n a
  let q := rev n b
  let g := Nat.gcd p q
  let r := q/g
  let s := p/g
  let top := (bit n - 1) / max r s
  let test := fun c d => a*rev n c != b*rev n d || f c d
  let e := wt width (r*first) x
  let h := wt width (s*first) y
  ((p != 0) || (q != 0)) &&
    (first > top || e > k || h > l ||
      seek test r s x y top (n-width) width first (k-e) (l-h))

end Diffraction.Optics
