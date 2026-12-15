import Diffraction.Family.Tiles
import Diffraction.Family.Four72CellE

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,1328496901,3773491659018]
private def partB := [508161,1949954,46645508,7131513094]

private theorem tile26 : Band (CheckedCell 43 72 12 30) 26 27 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile27 : Band (CheckedCell 43 72 12 30) 27 28 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile28 : Band (CheckedCell 43 72 12 30) 28 29 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile29 : Band (CheckedCell 43 72 12 30) 29 30 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile30 : Band (CheckedCell 43 72 12 30) 30 31 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour72CellF : Band (CheckedCell 43 72 12 30) 26 31 :=
  (Band.join (Band.join tile26 tile27) (Band.join tile28 (Band.join tile29 tile30)))
