import Diffraction.Optics.Regions

set_option autoImplicit false
namespace Diffraction.Optics
open Atlas
open Enumeration.Manifest


/-! One-based atlas addresses. These small lemmas combine results
of separately replayable kernel decisions. -/

def atRow (j : ℕ) : Task :=
  problem (entries[j-1]?.getD ⟨0,⟨0,0,0⟩,0,0,0,0,0,0,0,0,0,0,false,false,0⟩)

theorem pairs_done {x : Task}
    (a : x.pair = true) (b : x.turn.pair = true)
    (c : x.reflect.pair = true) (d : x.reflect.turn.pair = true) :
    x.done = true := by
  rw [Task.done,Task.region,Task.region,a,b,c,d];rfl

theorem singles_done {x : Task}
    (a : x.all 0 = true) (a' : x.swap.all 1 = true)
    (b : x.turn.all 0 = true) (b' : x.turn.swap.all 1 = true)
    (c : x.reflect.all 0 = true) (c' : x.reflect.swap.all 1 = true)
    (d : x.reflect.turn.all 0 = true) (d' : x.reflect.turn.swap.all 1 = true) :
    x.done = true := by
  apply pairs_done
  · rw [Task.pair,a,a'];rfl
  · rw [Task.pair,b,b'];rfl
  · rw [Task.pair,c,c'];rfl
  · rw [Task.pair,d,d'];rfl

end Diffraction.Optics
