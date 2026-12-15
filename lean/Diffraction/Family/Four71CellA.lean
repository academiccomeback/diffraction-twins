import Diffraction.Family.Tiles
import Diffraction.Family.Four69CellF

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [12271747,127713540,66470148,74906026119,500735888108007319373680737796255]
private def partB := [508161,1949954,46645508]

private theorem tile0 : Band (CheckedCell 19 71 11 30) 0 1 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile1 : Band (CheckedCell 19 71 11 30) 1 2 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile2 : Band (CheckedCell 19 71 11 30) 2 3 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile3 : Band (CheckedCell 19 71 11 30) 3 4 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile4 : Band (CheckedCell 19 71 11 30) 4 5 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile5 : Band (CheckedCell 19 71 11 30) 5 6 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile6 : Band (CheckedCell 19 71 11 30) 6 7 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile7 : Band (CheckedCell 19 71 11 30) 7 8 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile8 : Band (CheckedCell 19 71 11 30) 8 9 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

private theorem tile9 : Band (CheckedCell 19 71 11 30) 9 10 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour71CellA : Band (CheckedCell 19 71 11 30) 0 10 :=
  (Band.join (Band.join (Band.join tile0 tile1) (Band.join tile2 (Band.join tile3 tile4))) (Band.join (Band.join tile5 tile6) (Band.join tile7 (Band.join tile8 tile9))))
