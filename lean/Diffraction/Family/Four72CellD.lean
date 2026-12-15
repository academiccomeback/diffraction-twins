import Diffraction.Family.Tiles
import Diffraction.Family.Four72CellC

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,1328496901,3773491659018]
private def partB := [508161,1949954,46645508,7131513094]

private theorem tile15 : Band (CheckedCell 43 72 12 30) 15 16 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile16 : Band (CheckedCell 43 72 12 30) 16 17 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile17 : Band (CheckedCell 43 72 12 30) 17 18 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile18 : Band (CheckedCell 43 72 12 30) 18 19 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile19 : Band (CheckedCell 43 72 12 30) 19 20 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile20 : Band (CheckedCell 43 72 12 30) 20 21 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour72CellD : Band (CheckedCell 43 72 12 30) 15 21 :=
  (Band.join (Band.join tile15 (Band.join tile16 tile17)) (Band.join tile18 (Band.join tile19 tile20)))
