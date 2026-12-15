import Diffraction.Family.Tiles
import Diffraction.Family.Four72CellD

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,1328496901,3773491659018]
private def partB := [508161,1949954,46645508,7131513094]

private theorem tile21 : Band (CheckedCell 43 72 12 30) 21 22 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile22 : Band (CheckedCell 43 72 12 30) 22 23 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile23 : Band (CheckedCell 43 72 12 30) 23 24 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile24 : Band (CheckedCell 43 72 12 30) 24 25 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile25 : Band (CheckedCell 43 72 12 30) 25 26 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour72CellE : Band (CheckedCell 43 72 12 30) 21 26 :=
  (Band.join (Band.join tile21 tile22) (Band.join tile23 (Band.join tile24 tile25)))
