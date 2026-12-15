import Diffraction.Atlas.Examples
import Diffraction.Enumeration.Presentations

/-! Snapshots of the search programs' output. Counts in these snapshots
measure operations in particular runs. The independent proof of exhaustive
coverage uses the mathematical search in Enumeration.Census. -/
set_option autoImplicit false
namespace Diffraction.Enumeration.Records
open Manifest Grid Routing
open Atlas (Entry Presents)

/-- Axis 0, 1 or 2 for a line job. Axis 3 designates a factor job. -/
structure Key where
  s : Shape
  axis : ℕ
  lengths : Shape
  deriving DecidableEq

structure Hit where
  a : ℕ
  b : ℕ
  sites : ℕ
  id : ℕ
  g : ℕ

/-- The first three counters are the main generated, examined and
tested fields. For planar factor jobs these count outer pairs, inner
assignments and final tests. For line jobs the first counts leaves. -/
structure Run where
  key : Key
  generated : ℕ
  examined : ℕ
  tested : ℕ
  hits : List Hit

structure Row where
  main : Run
  independent : Run
  control : Option Run

def jobs (s : Shape) : List Key :=
  (axes s).map (fun i => ⟨s,i.val,⟨0,0,0⟩⟩) ++ (factors s).map (fun v => ⟨s,3,v⟩)

def Hit.valid (s : Shape) (z : Hit) :=
  let x := Atlas.get z.id
  decide (1 ≤ z.id ∧ z.id ≤ 262 ∧ x.s = s ∧ z.sites = x.sites ∧ z.g < Atlas.sym s) &&
    (Atlas.oriented x z.g == (z.a,z.b))

def codes : List Hit → ℕ
  | [] => 0
  | h :: l => Atlas.bit h.id ||| codes l

def Run.valid (r : Run) := r.hits.all (Hit.valid r.key.s)

def Run.compares (r q : Run) := decide (r.key = q.key) &&
  (codes r.hits == codes q.hits) && q.valid

def Row.check (r : Row) :=
  r.main.valid && r.main.compares r.independent &&
    match r.control with
    | none => true
    | some q => r.main.compares q

end Diffraction.Enumeration.Records

