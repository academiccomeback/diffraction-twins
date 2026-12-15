import Diffraction.Family.Tiles
import Diffraction.Family.Four72CellG

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,1328496901,3773491659018]
private def partB := [508161,1949954,46645508,7131513094]

private theorem tile38 : Band (CheckedCell 43 72 12 30) 38 39 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile39 : Band (CheckedCell 43 72 12 30) 39 40 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile40 : Band (CheckedCell 43 72 12 30) 40 41 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile41 : Band (CheckedCell 43 72 12 30) 41 42 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile42 : Band (CheckedCell 43 72 12 30) 42 43 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour72CellH : Band (CheckedCell 43 72 12 30) 38 43 :=
  (Band.join (Band.join tile38 tile39) (Band.join tile40 (Band.join tile41 tile42)))

theorem special72 : Quad 72 12 30 :=
  tiled (n := 43) (by decide) (Band.join (Band.join (Band.join verifiedFour72CellA verifiedFour72CellB) (Band.join verifiedFour72CellC verifiedFour72CellD)) (Band.join (Band.join verifiedFour72CellE verifiedFour72CellF) (Band.join verifiedFour72CellG verifiedFour72CellH)))
