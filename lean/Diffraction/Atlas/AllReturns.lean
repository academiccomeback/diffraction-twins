import Diffraction.Atlas.ContactEdits
import Diffraction.Atlas.Case82

/-! Both minima and the full list of first optical matches for every
one of the 262 classes. Each equality is about sets of coordinates.
The two lists of positions on a return are independently chosen. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
namespace Diffraction.Atlas
open Enumeration.Grid

theorem exhaustive_returns : Exhausted := by
  apply close_rows
  intro P Q o
  exact optical82 (get_mem 82 (by decide)) (id_at _ (by decide) (by decide)) o

theorem page25 {x : Entry} (h : x ∈ entries) : RowResult x :=
  row_result h (exhaustive_returns _ h)

/-- The totals include positive-distance matches only. They give
the classes, distinct coordinate pairs, surviving pairs and classes
with at least one survivor, grouped by first optical radius. -/
theorem return_table :
    (∀ x ∈ entries, RowResult x) ∧
    [3,4,6].map tally = [(241,3480,3118,241),(16,215,112,16),(5,951,6,3)] ∧
    (six.map (fun x => (copyReturns x).card)).sum = 939 ∧
    [3,4,6,9,10].map withRadius = [241,16,3,1,1] ∧
    (matchedReturns (get 82) 8).ncard = 264144 ∧
    (matchedReturns (get 146) 8).ncard = 208494 :=
  ⟨fun _ h => page25 h, return_counts, copy_total, constrained_counts,
    matched82 (get_mem _ (by decide)) (id_at _ (by decide) (by decide)),
    matched146 (get_mem _ (by decide)) (id_at _ (by decide) (by decide))⟩

end Diffraction.Atlas
