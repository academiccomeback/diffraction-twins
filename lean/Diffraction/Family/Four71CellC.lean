import Diffraction.Family.Tiles
import Diffraction.Family.Four71CellB

/-! A disjoint part of the large affine search. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed.Fast

private def partA := [12271747,127713540,66470148,74906026119,500735888108007319373680737796255]
private def partB := [508161,1949954,46645508]

private theorem tile18 : Band (CheckedCell 19 71 11 30) 18 19 :=
  Band.single ⟨partA,partB,by decide +kernel⟩

theorem verifiedFour71CellC : Band (CheckedCell 19 71 11 30) 18 19 :=
  tile18

theorem special71 : Quad 71 11 30 :=
  tiled (n := 19) (by decide) (Band.join verifiedFour71CellA (Band.join verifiedFour71CellB verifiedFour71CellC))
