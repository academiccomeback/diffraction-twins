import Diffraction.Family.Tiles
import Diffraction.Family.Four72CellA

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,1328496901,3773491659018]
private def partB := [508161,1949954,46645508,7131513094]

private theorem tile6 : Band (CheckedCell 43 72 12 30) 6 7 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile7 : Band (CheckedCell 43 72 12 30) 7 8 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile8 : Band (CheckedCell 43 72 12 30) 8 9 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile9 : Band (CheckedCell 43 72 12 30) 9 10 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile10 : Band (CheckedCell 43 72 12 30) 10 11 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour72CellB : Band (CheckedCell 43 72 12 30) 6 11 :=
  (Band.join (Band.join tile6 tile7) (Band.join tile8 (Band.join tile9 tile10)))
