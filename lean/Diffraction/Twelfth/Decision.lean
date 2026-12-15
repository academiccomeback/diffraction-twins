import Diffraction.Twelfth.Axes

set_option autoImplicit false
namespace Diffraction.Twelfth
open Enumeration.Manifest Enumeration.Grid Recovery Finset
open scoped Real

/-! Exact recovery and sharp bounded error. Both positions are sampled
on one unknown mask. A report is a pair of reduced powers. -/

noncomputable section

abbrev Report := ℝ × ℝ
def report (c d i : ℕ) : Report := (reading c i, reading d i)
def error (r s : Report) := max |r.1 - s.1| |r.2 - s.2|

theorem triangle (u v w : Report) : error u w ≤ error u v + error v w := by
  unfold error
  apply max_le
  · exact (abs_sub_le _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  exact (abs_sub_le _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem symmetry (u v : Report) : error u v = error v u := by
  rw [error,error,abs_sub_comm u.1,abs_sub_comm u.2]

theorem minimum (z : Report) :
    ∃ i ∈ range 109, ∀ j ∈ range 109, error (report 1 12 i) z ≤ error (report 1 12 j) z :=
  exists_min_image _ _ ⟨0,mem_range.mpr (by decide)⟩

def decode (z : Report) : ℕ := Classical.choose (minimum z)

theorem exact_recovery {i : ℕ} (hi : i < 109) {z : Report}
    (hz : error (report 1 12 i) z < gap / 2) : decode z = i := by
  obtain ⟨hr,hm⟩ := Classical.choose_spec (minimum z)
  by_contra ne
  have lo : gap ≤ error (report 1 12 (decode z)) (report 1 12 i) :=
    separated (mem_range.mp hr) hi ne
  have up := lo.trans (triangle _ z _)
  rw [symmetry z] at up
  have he : error (report 1 12 (decode z)) z ≤ error (report 1 12 i) z :=
    hm i (mem_range.mpr hi)
  linarith only [hz,up,he]

def halfway (x y : Report) : Report := ((x.1+y.1)/2,(x.2+y.2)/2)

theorem half_error (x y : Report) : error x (halfway x y) = error x y / 2 := by
  have h : ∀ a b : ℝ, |a-(a+b)/2| = |a-b|/2 := by
    intro a b
    rw [show a-(a+b)/2 = (a-b)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change max |x.1-(x.1+y.1)/2| |x.2-(x.2+y.2)/2| = max |x.1-y.1| |x.2-y.2| / 2
  rw [h,h]
  rcases le_total |x.1-y.1| |x.2-y.2| with a|a
  · rw [max_eq_right a,max_eq_right (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 2))]
  rw [max_eq_left a,max_eq_left (div_le_div_of_nonneg_right a (by norm_num : (0:ℝ) ≤ 2))]

/-- No choice of decoder can include the closed endpoint. -/
theorem ambiguity (f : Report → ℕ) :
    ∃ i < 109, ∃ z, error (report 1 12 i) z = gap / 2 ∧ f z ≠ i := by
  let a := report 1 12 15
  let b := report 1 12 21
  have e : error a b = gap := closest
  by_cases h : f (halfway a b) = 15
  · refine ⟨21,by decide,halfway a b,?_,by omega⟩
    change error b (halfway a b) = gap / 2
    rw [show halfway a b = halfway b a by simp [halfway,add_comm],
      half_error,symmetry b,e]
  exact ⟨15,by decide,halfway a b,(half_error a b).trans (by rw [e]),h⟩

end

end Diffraction.Twelfth
