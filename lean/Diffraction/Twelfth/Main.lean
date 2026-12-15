import Diffraction.Twelfth.Bridge
import Diffraction.Twelfth.Tables

set_option autoImplicit false
namespace Diffraction.Twelfth
open Enumeration.Manifest Enumeration.Grid Recovery Finset
open scoped Real

/-! Sharp two-sample error tolerance in the fixed 12 by 12 channel grid. -/

theorem member {c : ℕ} (hc : c < 144) : ∃ r ∈ channels, r.channel = c := by
  apply List.mem_map.mp
  rw [complete]
  exact List.mem_range.mpr hc

/-- Includes coincident channels, both orderings and all conjugate choices. -/
theorem grid_upper {c d : ℕ} (hc : c < 144) (hd : d < 144) :
    ∃ i < 109, ∃ j < 109, i ≠ j ∧ distance c d i j ≤ gap := by
  obtain ⟨r,hr,rfl⟩ := member hc
  obtain ⟨s,hs,rfl⟩ := member hd
  exact covered good_pairs exact_rows intersections hr hs

theorem grid_optimal :
    (∀ i < 109, ∀ j < 109, i ≠ j → gap ≤ distance 1 12 i j) ∧
    distance 1 12 15 21 = gap ∧
    ∀ c < 144, ∀ d < 144, ∃ i < 109, ∃ j < 109, i ≠ j ∧ distance c d i j ≤ gap :=
  ⟨fun _ hi _ hj ne => separated hi hj ne, closest,fun _ hc _ hd => grid_upper hc hd⟩

theorem grid_ambiguity {c d : ℕ} (hc : c < 144) (hd : d < 144) (f : Report → ℕ) :
    ∃ i < 109, ∃ z, error (report c d i) z ≤ gap / 2 ∧ f z ≠ i := by
  obtain ⟨i,hi,j,hj,ne,hle⟩ := grid_upper hc hd
  let a := report c d i
  let b := report c d j
  have e : error a b / 2 ≤ gap / 2 :=
    div_le_div_of_nonneg_right hle (by norm_num : (0:ℝ) ≤ 2)
  by_cases h : f (halfway a b) = i
  · refine ⟨j,hj,halfway a b,?_,fun hh => ne (h.symm.trans hh)⟩
    change error b (halfway a b) ≤ gap / 2
    rw [show halfway a b = halfway b a by simp [halfway,add_comm], half_error,symmetry b]
    exact e
  exact ⟨i,hi,halfway a b,(half_error a b).le.trans e,h⟩

end Diffraction.Twelfth
