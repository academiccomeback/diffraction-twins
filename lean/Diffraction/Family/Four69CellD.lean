import Diffraction.Family.Tiles
import Diffraction.Family.Four69CellC

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,65026637959,1610611422838926,1008763572548385521810]
private def partB := [508161,1949954,46645508]

private theorem tile37 : Band (CheckedCell 59 69 9 30) 37 38 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile38 : Band (CheckedCell 59 69 9 30) 38 39 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile39 : Band (CheckedCell 59 69 9 30) 39 40 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile40 : Band (CheckedCell 59 69 9 30) 40 41 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile41 : Band (CheckedCell 59 69 9 30) 41 42 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile42 : Band (CheckedCell 59 69 9 30) 42 43 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile43 : Band (CheckedCell 59 69 9 30) 43 44 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour69CellD : Band (CheckedCell 59 69 9 30) 37 44 :=
  (Band.join (Band.join tile37 (Band.join tile38 tile39)) (Band.join (Band.join tile40 tile41) (Band.join tile42 tile43)))
