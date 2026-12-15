import Diffraction.Family.Tiles
import Diffraction.Family.Four71CellA

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [12271747,127713540,66470148,74906026119,500735888108007319373680737796255]
private def partB := [508161,1949954,46645508]

private theorem tile10 : Band (CheckedCell 19 71 11 30) 10 11 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile11 : Band (CheckedCell 19 71 11 30) 11 12 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile12 : Band (CheckedCell 19 71 11 30) 12 13 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile13 : Band (CheckedCell 19 71 11 30) 13 14 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile14 : Band (CheckedCell 19 71 11 30) 14 15 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile15 : Band (CheckedCell 19 71 11 30) 15 16 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile16 : Band (CheckedCell 19 71 11 30) 16 17 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile17 : Band (CheckedCell 19 71 11 30) 17 18 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour71CellB : Band (CheckedCell 19 71 11 30) 10 18 :=
  (Band.join (Band.join (Band.join tile10 tile11) (Band.join tile12 tile13)) (Band.join (Band.join tile14 tile15) (Band.join tile16 tile17)))
