import Diffraction.Atlas.Orient

set_option autoImplicit false
namespace Diffraction.Atlas
open Enumeration.Manifest


/-! The page 17 table. The last two counts refer to the insulating mask
with diagonal contacts, at zero and one additional site respectively. -/

structure Counts where
  classes : ℕ
  orientations : ℕ
  axes : ℕ
  survive : ℕ
  cornersOff : ℕ
  cornerSafe : ℕ
  deriving Repr, DecidableEq

def volumes := [54,55,60,64,66,70,72]
def bySize (n : ℕ) := entries.filter fun x => x.s.volume == n

def census (n : ℕ) : Counts :=
  let xs := bySize n
  ⟨xs.length,(xs.map Entry.orbit).sum,
    (xs.filter fun x => 0 < x.xy && 0 < x.xz).length,
    (xs.filter fun x => 1 < x.xy && 1 < x.xz).length,
    (xs.filter fun x => !x.corners).length,
    (xs.filter fun x => x.cornerSafe).length⟩

/-- These are only tests on the listed orientations. Excluding any
unlisted pair takes a separate exhaustion argument. -/
def limits (s : Shape) (p : Pair) : Bool :=
  if s.depth == 1 then
    decide (54 ≤ s.volume ∧ s.volume ≤ 55)
  else
    decide (60 ≤ s.volume ∧ s.volume ≤ 72) &&
      (64 ≤ s.volume || test s .xy p.1 || test s .xz p.1) &&
      (70 ≤ s.volume || can s .xy p.1 1 || can s .xz p.1 1) &&
      (72 ≤ s.volume || can s .corner p.2 1)

def clean (s : Shape) := (atlas s).all (limits s)

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem table : volumes.map census =
    [⟨1,4,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨4,16,0,0,0,0⟩,⟨8,46,1,0,0,0⟩,
     ⟨1,4,0,0,1,0⟩,⟨66,508,47,1,0,0⟩,⟨181,1324,44,0,3,1⟩] := by decide +kernel

theorem class_count : entries.length = 262 := by decide +kernel
theorem sequential : entries.map Entry.id = (List.range 262).map (· + 1) := by decide +kernel
theorem orientation_count : (shapes.map fun s => (atlas s).length).sum = 1906 := by decide +kernel
theorem partition : entries.all (fun x => volumes.contains x.s.volume) = true := by decide +kernel
theorem restrictions : shapes.all clean = true := by decide +kernel

end Diffraction.Atlas
