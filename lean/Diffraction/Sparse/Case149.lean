import Diffraction.Sparse.Part149Batch00
import Diffraction.Sparse.Part149Batch01
import Diffraction.Sparse.Part149Batch02
import Diffraction.Sparse.Part149Batch03
import Diffraction.Sparse.Part149Batch04
import Diffraction.Sparse.Part149Batch05
import Diffraction.Sparse.Part149Batch06
import Diffraction.Sparse.Part149Batch07
import Diffraction.Sparse.Part149Batch08

/-! Sorted product witnesses and all projected ties for this row. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace Diffraction.Sparse
open Atlas

theorem values149 : Catalog case149 124522 1187775701277385994428243759826864136192 22300745198530623141535718272648361505980416 :=
  (Catalog.merge (Catalog.merge (Catalog.merge chunk149at0 chunk149at15552) (Catalog.merge chunk149at31104 chunk149at46656)) (Catalog.merge (Catalog.merge chunk149at62208 chunk149at77760) (Catalog.merge chunk149at93312 (Catalog.merge chunk149at108864 chunk149at124416))))

end Diffraction.Sparse
