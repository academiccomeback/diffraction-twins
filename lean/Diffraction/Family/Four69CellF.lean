import Diffraction.Family.Tiles
import Diffraction.Family.Four69CellE

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,65026637959,1610611422838926,1008763572548385521810]
private def partB := [508161,1949954,46645508]

private theorem tile54 : Band (CheckedCell 59 69 9 30) 54 55 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile55 : Band (CheckedCell 59 69 9 30) 55 56 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile56 : Band (CheckedCell 59 69 9 30) 56 57 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile57 : Band (CheckedCell 59 69 9 30) 57 58 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile58 : Band (CheckedCell 59 69 9 30) 58 59 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour69CellF : Band (CheckedCell 59 69 9 30) 54 59 :=
  (Band.join (Band.join tile54 tile55) (Band.join tile56 (Band.join tile57 tile58)))

theorem special69 : Quad 69 9 30 :=
  tiled (n := 59) (by decide) (Band.join (Band.join verifiedFour69CellA (Band.join verifiedFour69CellB verifiedFour69CellC)) (Band.join verifiedFour69CellD (Band.join verifiedFour69CellE verifiedFour69CellF)))
