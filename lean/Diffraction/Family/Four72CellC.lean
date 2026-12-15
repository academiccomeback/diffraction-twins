import Diffraction.Family.Tiles
import Diffraction.Family.Four72CellB

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,1328496901,3773491659018]
private def partB := [508161,1949954,46645508,7131513094]

private theorem tile11 : Band (CheckedCell 43 72 12 30) 11 12 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile12 : Band (CheckedCell 43 72 12 30) 12 13 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile13 : Band (CheckedCell 43 72 12 30) 13 14 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile14 : Band (CheckedCell 43 72 12 30) 14 15 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour72CellC : Band (CheckedCell 43 72 12 30) 11 15 :=
  (Band.join (Band.join tile11 tile12) (Band.join tile13 tile14))
