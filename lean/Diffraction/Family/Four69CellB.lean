import Diffraction.Family.Tiles
import Diffraction.Family.Four69CellA

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,65026637959,1610611422838926,1008763572548385521810]
private def partB := [508161,1949954,46645508]

private theorem tile12 : Band (CheckedCell 59 69 9 30) 12 13 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile13 : Band (CheckedCell 59 69 9 30) 13 14 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile14 : Band (CheckedCell 59 69 9 30) 14 15 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile15 : Band (CheckedCell 59 69 9 30) 15 16 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile16 : Band (CheckedCell 59 69 9 30) 16 17 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile17 : Band (CheckedCell 59 69 9 30) 17 18 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile18 : Band (CheckedCell 59 69 9 30) 18 19 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile19 : Band (CheckedCell 59 69 9 30) 19 20 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile20 : Band (CheckedCell 59 69 9 30) 20 21 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile21 : Band (CheckedCell 59 69 9 30) 21 22 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile22 : Band (CheckedCell 59 69 9 30) 22 23 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile23 : Band (CheckedCell 59 69 9 30) 23 24 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile24 : Band (CheckedCell 59 69 9 30) 24 25 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour69CellB : Band (CheckedCell 59 69 9 30) 12 25 :=
  (Band.join (Band.join (Band.join tile12 (Band.join tile13 tile14)) (Band.join tile15 (Band.join tile16 tile17))) (Band.join (Band.join tile18 (Band.join tile19 tile20)) (Band.join (Band.join tile21 tile22) (Band.join tile23 tile24))))
