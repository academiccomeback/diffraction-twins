import Diffraction.Returns.Blocks

/-! # Kernel tests for the minimum RMS distances

Each certificate lists candidate words, sorted into contiguous blocks by
a projection of the full histogram. Words with the same projection are
compared in pairs. This file contains the computational part only.
The mathematical argument justifying the projections is separate. -/
set_option autoImplicit false
namespace Diffraction.Margin
open Returns

/-- One slot or three slots. Bits 18 and above select the source when
both are allowed. Empty slots in the four-edit representation use 63. -/
def expand (r m u : Nat) :=
  (if r = 1 then u % 64 + 16777152 else u % 262144 + 16515072) +
  (if (if m = 2 then u / 262144 != 0 else m == 1) then 16777216 else 0)

def photo (r m u : Nat) :=
  let p := packed (expand r m (u % 524288))
  (p % (1 <<< 564)) * (p / (1 <<< 564))

/-- The least significant bit in each of the first 93 base-64 digits. -/
def units : Nat := ((1 <<< 558) - 1) / 63

/-- A differing low bit costs at least 1. If the next bit differs and
the low bits agree, the squared difference costs at least 4. -/
def score (a b : Nat) : Nat :=
  let z := a ^^^ b
  let p := z &&& units
  let q := (z / 2) &&& units
  p % 63 + 4 * ((q ^^^ (p &&& q)) % 63)

def joinDigits (k i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => joinDigits k i n + if n % k = i then 63 <<< (6*n) else 0

def view (k i : Nat) : Nat :=
  if k = 0 then 0 else joinDigits k i 93 + (63 <<< 558)

def ahead (r m d mask x : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, u =>
    let y := photo r m u
    if (x &&& mask) = (y &&& mask) then
      decide (d ≤ score x y) && ahead r m d mask x n (u / 524288)
    else true

def scan (r m d mask : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, lo, hi => decide (lo ≤ hi)
  | n+1, u, lo, hi =>
    let x := photo r m u
    let k := x &&& mask
    decide (lo ≤ k) && decide (k < hi) && ahead r m d mask x n (u / 524288) &&
      scan r m d mask n (u / 524288) k hi

inductive Survey (r m d mask : Nat) : Nat → Nat → Nat → Prop where
  | leaf {lo hi n : Nat} (u : Nat) (h : scan r m d mask n u lo hi = true) :
      Survey r m d mask n lo hi
  | merge {a b lo mid hi : Nat} (l : Survey r m d mask a lo mid)
      (q : Survey r m d mask b mid hi) : Survey r m d mask (a+b) lo hi

end Diffraction.Margin
