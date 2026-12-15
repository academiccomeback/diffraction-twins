import Diffraction.Atlas.Profile
import Diffraction.Atlas.P25
import Diffraction.Sparse.First
import Diffraction.Sparse.Three
import Diffraction.Optics.Checks.Aggregate
import Diffraction.Optics.Checks.Six5
import Diffraction.Optics.Checks.Six85
import Diffraction.Optics.Checks.Six97
import Diffraction.Optics.Checks.Six146

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Combine the independent arguments over actual row identifiers.
The two deeper constrained searches are used only for their respective
rows. No assertion about how the lists were generated is needed. -/

open Optics.Checks

def Exhausted := ∀ x ∈ entries, Covers x

theorem close_rows (a : Covers (get 82)) : Exhausted := by
  have add : Additional := by
    intro j hj
    simp only [remaining,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Sparse.first
    · exact Sparse.row2
    · exact Optics.complete (get_mem 5 (by decide)) (by decide +kernel) full5
    · exact a
    · exact Optics.complete (get_mem 85 (by decide)) (by decide +kernel) full85
    · exact Optics.complete (get_mem 97 (by decide)) (by decide +kernel) full97
    · exact Optics.complete (get_mem 146 (by decide)) (by decide +kernel) full146
    · exact Sparse.row149
    exact Sparse.row150
  intro x h
  exact Optics.at_member (gathered add) h

structure RowResult (x : Entry) : Prop where
  optical : OpticalRadius x (radius x.id)
  constrained : ConstrainedRadius x (target x.id)
  membership : ∀ P Q, (P,Q) ∈ allReturns x ↔ Optical x (radius x.id) P Q
  retained : ∀ P Q, (P,Q) ∈ workingReturns x ↔ Constrained x (radius x.id) P Q
  balanced : ∀ P Q, (P,Q) ∈ allReturns x →
    distance x.A P = radius x.id ∧ distance x.B Q = radius x.id
  copies : radius x.id = 6 →
    ∀ P Q, (P,Q) ∈ copyReturns x ↔ Optical x 6 P Q ∧ TrivialPair P Q
  exceptions : radius x.id < target x.id ↔ x.id = 82 ∨ x.id = 146

theorem row_result {x : Entry} (h : x ∈ entries) (c : Covers x) : RowResult x := by
  have e := exclusion82 (get_mem 82 (by decide)) (id_at _ (by decide) (by decide))
  have f := exclusion146 (get_mem 146 (by decide)) (id_at _ (by decide) (by decide))
  exact ⟨optical_radius h c, full_result h c e f, fun _ _ => actual_iff h c,
    fun _ _ => working_iff h c, fun _ _ m => exact_edits h c ((actual_iff h c).mp m),
    fun r _ _ => copy_iff h c r, discrepancy h⟩

end Diffraction.Atlas
