import Diffraction.Atlas.Translation
import Diffraction.Atlas.Book

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! For the slowest optical return, check which comparisons are
just translations or inverted copies. -/

def six := entries.filter (fun x => radius x.id == 6)

def classify (x : Entry) (p : Pair) :=
  if obvious x.s p then !electrical x.s p.1 p.2 else separated x.s p

def copies (x : Entry) := (hits x.id).filter (obvious x.s)

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem classify_six : six.all (fun x => (hits x.id).all (classify x)) = true := by
  decide +kernel

theorem number_of_copies : (six.map (fun x => (copies x).length)).sum = 939 := by
  decide +kernel

end Diffraction.Atlas
