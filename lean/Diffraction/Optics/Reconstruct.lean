import Diffraction.Optics.Words

set_option autoImplicit false
namespace Diffraction.Optics
open Atlas
open Enumeration.Manifest


/-! Recover a layer from the product of its radix-four word with
its reversal. In a normalized word both endpoint bits are one.
After i pairs have been fixed, the next base-four digit of the
residual is precisely the sum of the next two bits, including carries.
The test at a leaf checks the entire product. -/

abbrev Consumer := ℕ → ℕ → Bool

/-- Cost of changing just the two outside digits of v in width n+2. -/
def toll (n v l r : ℕ) := ((v &&& 1) ^^^ l) + ((v >>> (n+1)) ^^^ r)
def middle (n v : ℕ) := (v >>> 1) % bit n
def addEnds (y i j l r : ℕ) := y + (l <<< i) + (r <<< j)

def fill (f : Consumer) (t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, k, u, v, y => t != u*v || f y k
  | 1, i, w, k, u, v, y =>
    let d := bit (2*i)
    (w > k || t != u*v || f y (k-w)) &&
      ((1-w) > k || t != (u+d)*(v+d) || f (y+bit i) (k-(1-w)))
  | n+2, i, w, k, u, v, y =>
    let j := i+n+1
    let digit := ((t-u*v) >>> (2*i)) &&& 3
    let go := fun l r =>
      let fee := toll n w l r
      fee > k || fill f t n (i+1) (middle n w) (k-fee)
        (addEnds u (2*i) (2*j) l r)
        (addEnds v (2*i) (2*j) r l)
        (addEnds y i j l r)
    if digit == 0 then go 0 0
    else if digit == 1 then go 0 1 && go 1 0
    else if digit == 2 then go 1 1
    else true

def start (f : Consumer) (t n w k : ℕ) :=
  let fee := toll n w 1 1
  let ends := 1 + bit (2*(n+1))
  fee > k || fill f t n 1 (middle n w) (k-fee) ends ends (1 + bit (n+1))

/-- Drop all low zeroes first, then all high zeroes. The invariant when
allowLow is false is that the sought word is odd. -/
def trim (f : Consumer) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool
  | 0, t, _, k, _, _ => t != 0 || f 0 k
  | n+1, t, w, k, off, allowLow =>
    if t &&& 3 == 0 then
      (!allowLow || (w &&& 1) > k ||
        trim f n (t >>> 2) (w >>> 1) (k-(w &&& 1)) (off+1) true) &&
      ((w >>> n) > k ||
        trim f n (t >>> 2) (low n w) (k-(w >>> n)) off false)
    else if n == 0 then
      1-w > k || t != 1 || f (bit off) (k-(1-w))
    else
      start (fun b e => f (b <<< off) e) t (n-1) w k

end Diffraction.Optics
