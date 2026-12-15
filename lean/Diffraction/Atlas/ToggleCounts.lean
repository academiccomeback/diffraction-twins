import Diffraction.Atlas.Twice
import Diffraction.Atlas.TwoSets

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Both two-change counts, evaluated over sets of actual coordinates. -/
open scoped Classical

theorem editSets_count {s : Shape} (g : graphs s = true) (a : ℕ) (b : Bool) :
    (editSets s (pixels s a) b).card = twice s a b := by
  have terms (S : Finset (Routing.Mask Axis)) : S.card = ∑ _u ∈ S, 1 := by simp
  rw [editSets,terms,sum_filter,pairs_sum,twice,total_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [total_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [edited_two (mem_range.mp hi) (mem_range.mp hj)]
  have e (u : ℕ) :
      (Cross 0 Face (dims s) (pixels s u) ↔ b = true) ↔
        (test s .face u == b) = true := by
    rw [beq_iff_eq]
    exact (iff_congr ((test_iff (r:=.face) g).symm) Iff.rfl).trans Bool.eq_iff_iff.symm
  exact if_congr (e _) rfl rfl

set_option maxRecDepth 8192
theorem figure_one :
    let s : Shape := ⟨6,9,1⟩
    (pairs s).card = 1431 ∧ (editSets s (pixels s pa) false).card = 18 ∧
    (editSets s (pixels s pb) true).card = 27 := by
  dsimp only
  rw [pairs_card,editSets_count graph6,editSets_count graph6,break54,start54]
  decide +kernel

theorem figure_six :
    let s : Shape := ⟨7,5,2⟩
    (pairs s).card = 2415 ∧ (editSets s (pixels s fa) false).card = 55 ∧
    (editSets s (pixels s fb) true).card = 49 := by
  dsimp only
  rw [pairs_card,editSets_count graph7,editSets_count graph7,break70,start70]
  decide +kernel

end Diffraction.Atlas
