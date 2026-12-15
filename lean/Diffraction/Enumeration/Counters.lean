import Diffraction.Enumeration.Matrix

/-! Parallel counters for the population, bond and signed lag tests.
A natural number represents one binary column, not a single count. -/
set_option autoImplicit false
namespace Diffraction.Enumeration.Matrix

def seenTwice (seen : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x &&& seen) ||| seenTwice (x ||| seen) xs

def accum (p : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (p,[])
  | [x] => (p ^^^ x,[p &&& x])
  | x :: y :: xs =>
    let t := p ^^^ x
    let r := accum (t ^^^ y) xs
    (r.1, ((p &&& x) ||| (t &&& y)) :: r.2)

def down : List ℕ → ℕ × List ℕ
  | [] => (0,[])
  | x :: xs => accum x xs

/-- Nonzero bits exhibit unequal sums in the lowest `k` places. -/
def differ (k : ℕ) (xs ys : List ℕ) : ℕ :=
  match k with
  | 0 => 0
  | n+1 =>
    if xs.isEmpty && ys.isEmpty then 0 else
    let a := down xs
    let b := down ys
    (a.1 ^^^ b.1) ||| differ n a.2 b.2

def unionBits : List ℕ → ℕ
  | [] => 0
  | x :: xs => x ||| unionBits xs

def interBits (base : ℕ) : List ℕ → ℕ
  | [] => base
  | x :: xs => x &&& interBits base xs

end Diffraction.Enumeration.Matrix
