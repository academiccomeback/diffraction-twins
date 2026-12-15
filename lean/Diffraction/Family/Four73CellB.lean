import Diffraction.Family.Tiles
import Diffraction.Family.Four73CellA

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,1872609413,324205245983151170177704519969830256806]
private def partB := [508161,1949954,46645508]

private theorem tile12 : Band (CheckedCell 23 73 13 30) 12 13 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile13 : Band (CheckedCell 23 73 13 30) 13 14 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile14 : Band (CheckedCell 23 73 13 30) 14 15 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile15 : Band (CheckedCell 23 73 13 30) 15 16 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile16 : Band (CheckedCell 23 73 13 30) 16 17 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile17 : Band (CheckedCell 23 73 13 30) 17 18 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile18 : Band (CheckedCell 23 73 13 30) 18 19 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile19 : Band (CheckedCell 23 73 13 30) 19 20 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile20 : Band (CheckedCell 23 73 13 30) 20 21 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile21 : Band (CheckedCell 23 73 13 30) 21 22 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile22 : Band (CheckedCell 23 73 13 30) 22 23 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour73CellB : Band (CheckedCell 23 73 13 30) 12 23 :=
  (Band.join (Band.join (Band.join tile12 tile13) (Band.join tile14 (Band.join tile15 tile16))) (Band.join (Band.join tile17 (Band.join tile18 tile19)) (Band.join tile20 (Band.join tile21 tile22))))

theorem special73 : Quad 73 13 30 :=
  tiled (n := 23) (by decide) (Band.join verifiedFour73CellA verifiedFour73CellB)
