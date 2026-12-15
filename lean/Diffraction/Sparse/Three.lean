import Diffraction.Sparse.Ties
import Diffraction.Sparse.Case2
import Diffraction.Sparse.Case149
import Diffraction.Sparse.Case150

set_option autoImplicit false
noncomputable section
namespace Diffraction.Sparse
open Atlas Optics
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid

/-! Three-edit returns on the 55-site sheet and both remaining
8 × 3 × 3 rows. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem row2 : Covers (get 2) :=
  covers (x:=case2) (get_mem 2 (by decide)) values2 tests2
    (by decide +kernel) (by decide +kernel) (by
      simp only [sum_range_succ,sum_range_zero]
      decide +kernel)

theorem row149 : Covers (get 149) :=
  covers (x:=case149) (get_mem 149 (by decide)) values149 tests149
    (by decide +kernel) (by decide +kernel) (by
      simp only [sum_range_succ,sum_range_zero]
      decide +kernel)

theorem row150 : Covers (get 150) :=
  covers (x:=case150) (get_mem 150 (by decide)) values150 tests150
    (by decide +kernel) (by decide +kernel) (by
      simp only [sum_range_succ,sum_range_zero]
      decide +kernel)

end Diffraction.Sparse
