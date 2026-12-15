import Diffraction.Atlas.Case82.Result
import Diffraction.Atlas.Case82.Receipt

/-!
# All unrestricted optical returns for atlas entry 82 at radius at most six

This conclusion applies to the two actual edited sets. Contacts may
change. The population profiles and all slice-group comparisons are
checked in Lean, including every smaller positive edit radius.
-/

set_option autoImplicit false
namespace Diffraction.Atlas
open Enumeration.Grid

theorem optical82 {x : Entry} (hx : x ∈ entries) (i : x.id = 82)
    {P Q} (o : Optical x 6 P Q) : (encode x.s P, encode x.s Q) ∈ hits 82 :=
  Case82.of_success Case82.cache Case82.all_searches hx i o

end Diffraction.Atlas

