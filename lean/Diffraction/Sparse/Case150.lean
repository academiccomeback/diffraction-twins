import Diffraction.Sparse.Part150Batch00
import Diffraction.Sparse.Part150Batch01
import Diffraction.Sparse.Part150Batch02
import Diffraction.Sparse.Part150Batch03
import Diffraction.Sparse.Part150Batch04
import Diffraction.Sparse.Part150Batch05
import Diffraction.Sparse.Part150Batch06
import Diffraction.Sparse.Part150Batch07
import Diffraction.Sparse.Part150Batch08

/-! Sorted product witnesses and all projected ties for this row. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace Diffraction.Sparse
open Atlas

theorem values150 : Catalog case150 124520 5158571947163252290183970388262780928 22300745198530623141535718272648361505980416 :=
  (Catalog.merge (Catalog.merge (Catalog.merge chunk150at0 chunk150at15552) (Catalog.merge chunk150at31104 chunk150at46656)) (Catalog.merge (Catalog.merge chunk150at62208 chunk150at77760) (Catalog.merge chunk150at93312 (Catalog.merge chunk150at108864 chunk150at124416))))

end Diffraction.Sparse
