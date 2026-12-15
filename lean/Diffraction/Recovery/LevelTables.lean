import Diffraction.Recovery.LevelCounts
import Diffraction.Recovery.MeshMasks

/-!
# Certified one-toggle histograms

Both the source mask and the electrode-independent diffraction model use
the coordinates of the finite witnesses. A planar example has depth one.
Theorem 3 boards are checked through the same bit tests as the continuum
bounds. Each entry is (power, number of editing sites).
-/

set_option autoImplicit false
namespace Diffraction.Recovery.Levels
open Enumeration.Manifest Enumeration.Grid
open Diffraction.Continuum.Check (repeaterA repeaterB encodes)

def evenA : ℕ := 0xa1451428afffffffffc64c98c993
def evenB : ℕ := 0x810410208ddbbbbb775f7efbefdf

set_option synthInstance.maxSize 512
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem even_masks :
    encodes 19 6 evenA (Repeater.live 2 2) ∧ encodes 19 6 evenB (Repeater.dead 2 2) := by
  unfold encodes Repeater.live Repeater.dead
  constructor <;> decide +kernel

def planeALevels : Histogram := [(36,7),(43,24),(57,12),(64,11)]

theorem planeA_exact : Exact .sixth ⟨6,9,1⟩ pa (0,7) 49 planeALevels := by
  apply certify <;> decide +kernel

def planeBLevels : Histogram := [(37,14),(39,6),(48,9),(52,9),(61,12),(63,4)]

theorem planeB_exact : Exact .sixth ⟨6,9,1⟩ pb (5,3) 49 planeBLevels := by
  apply certify <;> decide +kernel

theorem plane_margin {x y : Site Axis}
    (hx : x ∈ Routing.box (dims ⟨6,9,1⟩)) (hy : y ∈ Routing.box (dims ⟨6,9,1⟩)) :
    (1:ℝ) ≤ |power (toggle (sites (pixels ⟨6,9,1⟩ pa)) x) Mode.sixth.frequency -
      power (toggle (sites (pixels ⟨6,9,1⟩ pb)) y) Mode.sixth.frequency| := by
  simpa only [Nat.cast_one] using margin (L := 1) planeA_exact planeB_exact (by decide +kernel) hx hy

def forcedALevels : Histogram := [(37,25),(49,19),(53,15),(65,11)]

theorem forcedA_exact : Exact .diagonal ⟨7,5,2⟩ fa (7,-1) 50 forcedALevels := by
  apply certify <;> decide +kernel

def forcedBLevels : Histogram := [(41,46),(61,24)]

theorem forcedB_exact : Exact .diagonal ⟨7,5,2⟩ fb (5,-5) 50 forcedBLevels := by
  apply certify <;> decide +kernel

theorem forced_margin {x y : Site Axis}
    (hx : x ∈ Routing.box (dims ⟨7,5,2⟩)) (hy : y ∈ Routing.box (dims ⟨7,5,2⟩)) :
    (4:ℝ) ≤ |power (toggle (sites (pixels ⟨7,5,2⟩ fa)) x) Mode.diagonal.frequency -
      power (toggle (sites (pixels ⟨7,5,2⟩ fb)) y) Mode.diagonal.frequency| := by
  exact margin (L := 4) forcedA_exact forcedB_exact (by decide +kernel) hx hy

def repeaterALevels : Histogram := [(634,78),(680,55),(692,49),(738,52)]

theorem repeaterA_exact : Exact .quarter ⟨26,9,1⟩ repeaterA (26,3) 685 repeaterALevels := by
  apply certify <;> decide +kernel

def repeaterBLevels : Histogram := [(648,71),(650,70),(722,34),(724,59)]

theorem repeaterB_exact : Exact .quarter ⟨26,9,1⟩ repeaterB (19,18) 685 repeaterBLevels := by
  apply certify <;> decide +kernel

theorem repeater_margin {x y : Site Axis}
    (hx : x ∈ Routing.box (dims ⟨26,9,1⟩)) (hy : y ∈ Routing.box (dims ⟨26,9,1⟩)) :
    (14:ℝ) ≤ |power (toggle (sites (pixels ⟨26,9,1⟩ repeaterA)) x) Mode.quarter.frequency -
      power (toggle (sites (pixels ⟨26,9,1⟩ repeaterB)) y) Mode.quarter.frequency| := by
  exact margin (L := 14) repeaterA_exact repeaterB_exact (by decide +kernel) hx hy

def evenALevels : Histogram := [(41,86),(61,28)]

theorem evenA_exact : Exact .quarter ⟨19,6,1⟩ evenA (-5,-5) 50 evenALevels := by
  apply certify <;> decide +kernel

def evenBLevels : Histogram := [(41,48),(61,66)]

theorem evenB_exact : Exact .quarter ⟨19,6,1⟩ evenB (5,5) 50 evenBLevels := by
  apply certify <;> decide +kernel

def stripALevels : Histogram := [(122,12),(144,13),(148,11)]

theorem stripA_exact : Exact .quarter ⟨12,3,1⟩ ra (-1,12) 145 stripALevels := by
  apply certify <;> decide +kernel

def stripBLevels : Histogram := [(128,9),(130,20),(162,4),(164,3)]

theorem stripB_exact : Exact .quarter ⟨12,3,1⟩ rb (-8,9) 145 stripBLevels := by
  apply certify <;> decide +kernel

theorem strip_margin {x y : Site Axis}
    (hx : x ∈ Routing.box (dims ⟨12,3,1⟩)) (hy : y ∈ Routing.box (dims ⟨12,3,1⟩)) :
    (6:ℝ) ≤ |power (toggle (sites (pixels ⟨12,3,1⟩ ra)) x) Mode.quarter.frequency -
      power (toggle (sites (pixels ⟨12,3,1⟩ rb)) y) Mode.quarter.frequency| := by
  exact margin (L := 6) stripA_exact stripB_exact (by decide +kernel) hx hy

def spatialALevels : Histogram := [(37,23),(49,17),(53,15),(65,9)]

theorem spatialA_exact : Exact .quarter ⟨8,4,2⟩ va (-7,1) 50 spatialALevels := by
  apply certify <;> decide +kernel

def spatialBLevels : Histogram := [(41,42),(61,22)]

theorem spatialB_exact : Exact .quarter ⟨8,4,2⟩ vb (-5,5) 50 spatialBLevels := by
  apply certify <;> decide +kernel

theorem spatial_margin {x y : Site Axis}
    (hx : x ∈ Routing.box (dims ⟨8,4,2⟩)) (hy : y ∈ Routing.box (dims ⟨8,4,2⟩)) :
    (4:ℝ) ≤ |power (toggle (sites (pixels ⟨8,4,2⟩ va)) x) Mode.quarter.frequency -
      power (toggle (sites (pixels ⟨8,4,2⟩ vb)) y) Mode.quarter.frequency| := by
  exact margin (L := 4) spatialA_exact spatialB_exact (by decide +kernel) hx hy

def stackedALevels : Histogram := [(81,22),(101,24),(121,14)]

theorem stackedA_exact : Exact .quarter ⟨6,5,2⟩ ta (10,0) 100 stackedALevels := by
  apply certify <;> decide +kernel

def stackedBLevels : Histogram := [(85,20),(89,18),(113,18),(117,4)]

theorem stackedB_exact : Exact .quarter ⟨6,5,2⟩ tb (6,-8) 100 stackedBLevels := by
  apply certify <;> decide +kernel

theorem stacked_margin {x y : Site Axis}
    (hx : x ∈ Routing.box (dims ⟨6,5,2⟩)) (hy : y ∈ Routing.box (dims ⟨6,5,2⟩)) :
    (4:ℝ) ≤ |power (toggle (sites (pixels ⟨6,5,2⟩ ta)) x) Mode.quarter.frequency -
      power (toggle (sites (pixels ⟨6,5,2⟩ tb)) y) Mode.quarter.frequency| := by
  exact margin (L := 4) stackedA_exact stackedB_exact (by decide +kernel) hx hy

def cornersALevels : Histogram := [(85,20),(89,18),(113,18),(117,16)]

theorem cornersA_exact : Exact .quarter ⟨6,6,2⟩ ca (8,6) 100 cornersALevels := by
  apply certify <;> decide +kernel

def cornersBLevels : Histogram := [(81,22),(101,36),(121,14)]

theorem cornersB_exact : Exact .quarter ⟨6,6,2⟩ cb (10,0) 100 cornersBLevels := by
  apply certify <;> decide +kernel

theorem corners_margin {x y : Site Axis}
    (hx : x ∈ Routing.box (dims ⟨6,6,2⟩)) (hy : y ∈ Routing.box (dims ⟨6,6,2⟩)) :
    (4:ℝ) ≤ |power (toggle (sites (pixels ⟨6,6,2⟩ ca)) x) Mode.quarter.frequency -
      power (toggle (sites (pixels ⟨6,6,2⟩ cb)) y) Mode.quarter.frequency| := by
  exact margin (L := 4) cornersA_exact cornersB_exact (by decide +kernel) hx hy

end Diffraction.Recovery.Levels

