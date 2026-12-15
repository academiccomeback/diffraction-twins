import Diffraction.Enumeration.Checks.Planar
import Diffraction.Enumeration.Checks.Small
import Diffraction.Enumeration.Checks.Spatial

/-! Exhaustion of the planar and spatial searches. For every jointly
tight robust pair, the two row-major encodings occur together in the
oriented list for that exact shape. The graph and correlation theorems
for the listed representatives are independent of this inclusion. -/
set_option autoImplicit false
namespace Diffraction.Enumeration
open Manifest Routing

theorem census (spatial : Bool) (s : Manifest.Shape)
    (hs : s ∈ Manifest.boxes spatial 1 (if spatial then 72 else 55))
    {A B : Routing.Mask Manifest.Axis}
    (h : Robust 0 (Grid.dims s) A B) (tight : Joint (Grid.dims s) A B) :
    (Grid.encode s A, Grid.encode s B) ∈ Atlas.atlas s := by
  cases spatial
  · exact Checks.allPlanar s hs h tight
  · exact Checks.allSpatial s hs h tight

end Diffraction.Enumeration
