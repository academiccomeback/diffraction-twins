import Diffraction.Sparse.Part2Batch00
import Diffraction.Sparse.Part2Batch01
import Diffraction.Sparse.Part2Batch02
import Diffraction.Sparse.Part2Batch03

/-! Sorted product witnesses and all projected ties for this row. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace Diffraction.Sparse
open Atlas

theorem values2 : Catalog case2 55533 159417111473706923004351688704 1298074214633706907132624082305024 :=
  (Catalog.merge (Catalog.merge chunk2at0 chunk2at15552) (Catalog.merge chunk2at31104 chunk2at46656))

end Diffraction.Sparse
