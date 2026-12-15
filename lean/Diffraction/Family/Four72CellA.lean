import Diffraction.Family.Tiles
import Diffraction.Family.Four66

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,1328496901,3773491659018]
private def partB := [508161,1949954,46645508,7131513094]

private theorem tile0 : Band (CheckedCell 43 72 12 30) 0 1 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile1 : Band (CheckedCell 43 72 12 30) 1 2 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile2 : Band (CheckedCell 43 72 12 30) 2 3 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile3 : Band (CheckedCell 43 72 12 30) 3 4 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile4 : Band (CheckedCell 43 72 12 30) 4 5 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile5 : Band (CheckedCell 43 72 12 30) 5 6 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour72CellA : Band (CheckedCell 43 72 12 30) 0 6 :=
  (Band.join (Band.join tile0 (Band.join tile1 tile2)) (Band.join tile3 (Band.join tile4 tile5)))
