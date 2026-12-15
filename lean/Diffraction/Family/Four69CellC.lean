import Diffraction.Family.Tiles
import Diffraction.Family.Four69CellB

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,65026637959,1610611422838926,1008763572548385521810]
private def partB := [508161,1949954,46645508]

private theorem tile25 : Band (CheckedCell 59 69 9 30) 25 26 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile26 : Band (CheckedCell 59 69 9 30) 26 27 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile27 : Band (CheckedCell 59 69 9 30) 27 28 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile28 : Band (CheckedCell 59 69 9 30) 28 29 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile29 : Band (CheckedCell 59 69 9 30) 29 30 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile30 : Band (CheckedCell 59 69 9 30) 30 31 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile31 : Band (CheckedCell 59 69 9 30) 31 32 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile32 : Band (CheckedCell 59 69 9 30) 32 33 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile33 : Band (CheckedCell 59 69 9 30) 33 34 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile34 : Band (CheckedCell 59 69 9 30) 34 35 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile35 : Band (CheckedCell 59 69 9 30) 35 36 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile36 : Band (CheckedCell 59 69 9 30) 36 37 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour69CellC : Band (CheckedCell 59 69 9 30) 25 37 :=
  (Band.join (Band.join (Band.join tile25 (Band.join tile26 tile27)) (Band.join tile28 (Band.join tile29 tile30))) (Band.join (Band.join tile31 (Band.join tile32 tile33)) (Band.join tile34 (Band.join tile35 tile36))))
