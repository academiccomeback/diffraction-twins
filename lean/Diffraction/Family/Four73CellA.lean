import Diffraction.Family.Tiles
import Diffraction.Family.Four71CellC

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [127713540,66470148,1872609413,324205245983151170177704519969830256806]
private def partB := [508161,1949954,46645508]

private theorem tile0 : Band (CheckedCell 23 73 13 30) 0 1 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile1 : Band (CheckedCell 23 73 13 30) 1 2 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile2 : Band (CheckedCell 23 73 13 30) 2 3 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile3 : Band (CheckedCell 23 73 13 30) 3 4 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile4 : Band (CheckedCell 23 73 13 30) 4 5 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile5 : Band (CheckedCell 23 73 13 30) 5 6 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile6 : Band (CheckedCell 23 73 13 30) 6 7 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile7 : Band (CheckedCell 23 73 13 30) 7 8 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile8 : Band (CheckedCell 23 73 13 30) 8 9 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile9 : Band (CheckedCell 23 73 13 30) 9 10 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile10 : Band (CheckedCell 23 73 13 30) 10 11 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile11 : Band (CheckedCell 23 73 13 30) 11 12 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour73CellA : Band (CheckedCell 23 73 13 30) 0 12 :=
  (Band.join (Band.join (Band.join tile0 (Band.join tile1 tile2)) (Band.join tile3 (Band.join tile4 tile5))) (Band.join (Band.join tile6 (Band.join tile7 tile8)) (Band.join tile9 (Band.join tile10 tile11))))
