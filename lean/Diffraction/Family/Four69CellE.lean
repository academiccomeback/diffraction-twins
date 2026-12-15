import Diffraction.Family.Tiles
import Diffraction.Family.Four69CellD

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,65026637959,1610611422838926,1008763572548385521810]
private def partB := [508161,1949954,46645508]

private theorem tile44 : Band (CheckedCell 59 69 9 30) 44 45 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile45 : Band (CheckedCell 59 69 9 30) 45 46 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile46 : Band (CheckedCell 59 69 9 30) 46 47 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile47 : Band (CheckedCell 59 69 9 30) 47 48 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile48 : Band (CheckedCell 59 69 9 30) 48 49 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile49 : Band (CheckedCell 59 69 9 30) 49 50 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile50 : Band (CheckedCell 59 69 9 30) 50 51 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile51 : Band (CheckedCell 59 69 9 30) 51 52 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile52 : Band (CheckedCell 59 69 9 30) 52 53 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile53 : Band (CheckedCell 59 69 9 30) 53 54 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour69CellE : Band (CheckedCell 59 69 9 30) 44 54 :=
  (Band.join (Band.join (Band.join tile44 tile45) (Band.join tile46 (Band.join tile47 tile48))) (Band.join (Band.join tile49 tile50) (Band.join tile51 (Band.join tile52 tile53))))
