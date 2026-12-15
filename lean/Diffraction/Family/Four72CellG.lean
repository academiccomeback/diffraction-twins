import Diffraction.Family.Tiles
import Diffraction.Family.Four72CellF

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,1328496901,3773491659018]
private def partB := [508161,1949954,46645508,7131513094]

private theorem tile31 : Band (CheckedCell 43 72 12 30) 31 32 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile32 : Band (CheckedCell 43 72 12 30) 32 33 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile33 : Band (CheckedCell 43 72 12 30) 33 34 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile34 : Band (CheckedCell 43 72 12 30) 34 35 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile35 : Band (CheckedCell 43 72 12 30) 35 36 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile36 : Band (CheckedCell 43 72 12 30) 36 37 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile37 : Band (CheckedCell 43 72 12 30) 37 38 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour72CellG : Band (CheckedCell 43 72 12 30) 31 38 :=
  (Band.join (Band.join tile31 (Band.join tile32 tile33)) (Band.join (Band.join tile34 tile35) (Band.join tile36 tile37)))
