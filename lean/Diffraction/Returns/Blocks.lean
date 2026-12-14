/-! # A certificate of distinct images, using only kernel arithmetic

Each 25-bit word specifies one of two original masks and at most four
edits. The packed integer holds the forward and reversed masks. The
64-bit remainder is *only* a separating test. Equal diffraction implies
equal keys. No converse and no primality assumption is used.
The large constants are checked against the published row lists in
the representation proof. -/
set_option autoImplicit false
namespace Diffraction.Returns

def source (b : Bool) : Nat := if b then 57861347508662217076312585016594501010124504788184478639934093938429345581866211916933706989608002920535958944044853533372539431305374533605181171999228576045505538947984151855787144868748601191563998948288277348275713414996755397170898797599546132284723880755053903032980099619033085210585966986383342010712099753596785873066277669437505 else 57875473813364330689145260918577527681816893258870569446365265111518675218191640629150673427099984302988750780047051040447332788355705637760872075575441937233748413427457465272679672969805484624494985867632753052869892993867364455724864032907980617565700551952749158847764955331242367027508013113561854065148687630918516016197192405749825

def lagIndex (i : Nat) := i % 6 + 11 * (i / 6)

def mark (i : Nat) : Nat :=
  if i < 54 then
    (1 <<< (6*lagIndex i)) ||| (1 <<< (6*(187-lagIndex i)))
  else 0

def packed (u : Nat) : Nat :=
  source (u / 16777216 != 0) ^^^ mark (u % 64) ^^^ mark (u / 64 % 64)
    ^^^ mark (u / 4096 % 64) ^^^ mark (u / 262144 % 64)

def fingerprint (p : Nat) : Nat :=
  ((p % (1 <<< 564)) * (p / (1 <<< 564))) % 18446744073709551557

def compiled (u : Nat) := fingerprint (packed u)

/-- Check a piece of a strictly increasing list in the interval [lo,hi). -/
def go : Nat → Nat → Nat → Nat → Bool
  | 0, _, lo, hi => decide (lo ≤ hi)
  | n+1, u, lo, hi =>
    let k := compiled (u % 33554432)
    decide (lo ≤ k) && go n (u / 33554432) (k+1) hi

/-- A tree of bounded kernel computations. This carries no assumption that
the words were honestly generated, free of omissions, or even canonical. -/
inductive Catalog : Nat → Nat → Nat → Prop where
  | leaf {lo hi n : Nat} (u : Nat) (h : go n u lo hi = true) : Catalog n lo hi
  | merge {a b lo mid hi : Nat} (l : Catalog a lo mid) (r : Catalog b mid hi) :
      Catalog (a+b) lo hi

end Diffraction.Returns
