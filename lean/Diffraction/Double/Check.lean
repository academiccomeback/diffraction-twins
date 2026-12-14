/-! Kernel checker for another finite image count. Index i denotes site
(i % 26, i / 26). The two integers per side are exact evaluations of
the original layout and its reversal. All constants are proved in Law. -/
set_option autoImplicit false
namespace Diffraction.Double

def fwd (b : Bool) : Nat :=
  if b then 5589006101316040862626499466493174097906319282534406418739704676840836376382924195484879603241697873123946202800659778945641082847
  else 6986257626645051078283124333116467622382899102846779158181661663156815687347050921132543167603771891532360241970195349861050927507

def rev (b : Bool) : Nat :=
  if b then 43664088682212583556180520190487892873108989102505617605689305571076164317649820630602029454312197872241611122009565522575925248516
  else 34931270945770066844944416152390314298487191283610637620485281326648695648637039272672400333770963472461362965243791368823217916436

def rank (i : Nat) := i%26 + 51*(i/26)
def side (u : Nat) := u / 65536 != 0
def next (u : Nat) := if u / 256 % 256 = u % 256 then 255 else u / 256 % 256
def slope (b : Bool) (i : Nat) : Int := if (fwd b).testBit (rank i) then -1 else 1
def term (b back : Bool) (i : Nat) : Int :=
  if i < 234 then slope b i * 2^(if back then 433 - rank i else rank i) else 0

def value (back : Bool) (u : Nat) : Int :=
  let b := side u
  ((if back then rev b else fwd b : Nat) : Int) + term b back (u%256) + term b back (next u)

def key (u : Nat) : Nat :=
  (value false u * value true u).toNat % 18446744073709551557

def check : Nat → Nat → Nat → Nat → Bool
  | 0, _, l, h => decide (l ≤ h)
  | n+1, u, l, h =>
    let x := key (u % 131072)
    decide (l ≤ x) && check n (u / 131072) (x+1) h

inductive Sorted : Nat → Nat → Nat → Prop where
  | leaf {l h n : Nat} (u : Nat) (p : check n u l h = true) : Sorted n l h
  | merge {a b l m h : Nat} (s : Sorted a l m) (t : Sorted b m h) : Sorted (a+b) l h

end Diffraction.Double
