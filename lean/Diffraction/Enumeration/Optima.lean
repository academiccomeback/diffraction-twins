import Diffraction.Enumeration.Census
import Diffraction.Enumeration.Ties
import Diffraction.Enumeration.SurveyCounts

/-! Public conclusions of the finite enumeration, including the six
optima, all ties and the interpretation of the counts in Survey.table.
The only inputs are the checked positive examples and the closed census. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Manifest Grid Routing

theorem exhaustive : Exhaustive := census

/-- 54 and 55 in the plane, then 60, 64, 70 and 72 in space. -/
theorem result1 : ExactMinima := exhaustive.minima

variable {s : Shape} {A B : Routing.Mask Axis}

/-- No padding is possible in a minimizer for any of the six problems. -/
theorem minima_bounds (h : Robust 0 (dims s) A B) : LowerBounds s A B :=
  exhaustive.lower_bounds h

/-- Exactly the indicated atlas IDs minimize each problem. -/
theorem minimizers (h : Robust 0 (dims s) A B) : Ties s A B :=
  exhaustive.ties h

/-- The two planar representatives, with horizontal contacts prescribed. -/
theorem planar_classification (h : Robust 0 (dims s) A B)
    (plane : s.depth = 1) (small : s.volume ≤ 55) : PlanarClasses s A B :=
  exhaustive.plane_class h plane small

theorem planar_direct (h : Robust 0 (dims s) A B) (plane : Planar s) (small : s.volume ≤ 55) :
    AlignedPlanar s A B ↔ s.volume = 55 :=
  exhaustive.aligned_iff h plane small

/-- Classification also for either input order of the transverse axes. -/
theorem classification (ha : A ⊆ box (dims s)) (hb : B ⊆ box (dims s))
    (small : s.volume ≤ if min s.height s.depth = 1 then 55 else 72) :
    (Robust 0 (dims s) A B ∧ Joint (dims s) A B) ↔ ∃! x, Represented s A B x :=
  exhaustive.represented_iff ha hb small

theorem sorted_classification (ha : A ⊆ box (dims s)) (hb : B ⊆ box (dims s))
    (sort : s.depth ≤ s.height) (small : s.volume ≤ if s.depth = 1 then 55 else 72) :
    (Robust 0 (dims s) A B ∧ Joint (dims s) A B) ↔
      (encode s A,encode s B) ∈ Atlas.atlas s :=
  (exhaustive.classification_iff ha hb sort small).trans
    (Atlas.unique_representative ha hb).symm

namespace Survey
variable {n : ℕ} {u : Pair}

theorem all_pairs : u ∈ pairs n ↔ Valid n u := mem_pairs exhaustive

theorem all_classes (T : Finset Pair) :
    T ∈ classes n ↔ ∃ u, Valid n u ∧ ∀ v, (v ∈ T ↔ Valid n v ∧ Equivalent v u) :=
  mem_classes exhaustive T

theorem volumes (h : Valid n u) : n ∈ [54,55,60,64,66,70,72] :=
  no_other_sizes exhaustive h

end Survey
end Diffraction.Enumeration

