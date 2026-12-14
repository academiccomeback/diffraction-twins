import Diffraction.Margin.Bounds
import Diffraction.Margin.List1_0_0
import Diffraction.Margin.List1_1_0
import Diffraction.Margin.List1_2_0
import Diffraction.Margin.List3_0_0
import Diffraction.Margin.List3_0_1
import Diffraction.Margin.List3_0_2
import Diffraction.Margin.List3_0_3
import Diffraction.Margin.List3_0_4
import Diffraction.Margin.List3_0_5
import Diffraction.Margin.List3_0_6
import Diffraction.Margin.List3_0_7
import Diffraction.Margin.List3_0_8
import Diffraction.Margin.List3_0_9
import Diffraction.Margin.List3_1_0
import Diffraction.Margin.List3_1_1
import Diffraction.Margin.List3_1_2
import Diffraction.Margin.List3_1_3
import Diffraction.Margin.List3_1_4
import Diffraction.Margin.List3_1_5
import Diffraction.Margin.List3_1_6
import Diffraction.Margin.List3_1_7
import Diffraction.Margin.List3_1_8
import Diffraction.Margin.List3_1_9
import Diffraction.Margin.List3_2_0
import Diffraction.Margin.List3_2_1
import Diffraction.Margin.List3_2_2
import Diffraction.Margin.List3_2_3

set_option autoImplicit false
noncomputable section
namespace Diffraction.Margin
open Returns General AddMonoidAlgebra Finset
open scoped Pointwise


/-! Finite proofs of all six lower bounds needed for the table.
The three two-edit bounds follow by inclusion in the three-edit class. -/

set_option maxRecDepth 8192 in
theorem length1 : ∑ i ∈ range (1+1), Nat.choose 54 i = 55 := by decide +kernel

theorem scheme1_0 : Scheme 1 0 14 0 := by
  have h : (data 1 0).card ≤ 55 := by
    have h := side_count 1 0 (by decide)
    rw [length1] at h
    exact h
  intro i hi
  have e : i=0 := by omega
  subst i
  exact survey_exhausts (by decide) (by decide) h survey1_0_0

theorem scheme1_1 : Scheme 1 1 12 0 := by
  have h : (data 1 1).card ≤ 55 := by
    have h := side_count 1 1 (by decide)
    rw [length1] at h
    exact h
  intro i hi
  have e : i=0 := by omega
  subst i
  exact survey_exhausts (by decide) (by decide) h survey1_1_0

theorem scheme1_2 : Scheme 1 2 8 0 := by
  have h : (data 1 2).card ≤ 109 := by
    have h := joint_count 1
    rw [length1] at h
    exact h
  intro i hi
  have e : i=0 := by omega
  subst i
  exact survey_exhausts (by decide) (by decide) h survey1_2_0

set_option maxRecDepth 8192 in
theorem length3 : ∑ i ∈ range (3+1), Nat.choose 54 i = 26290 := by decide +kernel

theorem scheme3_0 : Scheme 3 0 10 10 := by
  have h : (data 3 0).card ≤ 26290 := by
    have h := side_count 3 0 (by decide)
    rw [length3] at h
    exact h
  intro i hi
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact survey_exhausts (by decide) (by decide) h survey3_0_0
  · exact survey_exhausts (by decide) (by decide) h survey3_0_1
  · exact survey_exhausts (by decide) (by decide) h survey3_0_2
  · exact survey_exhausts (by decide) (by decide) h survey3_0_3
  · exact survey_exhausts (by decide) (by decide) h survey3_0_4
  · exact survey_exhausts (by decide) (by decide) h survey3_0_5
  · exact survey_exhausts (by decide) (by decide) h survey3_0_6
  · exact survey_exhausts (by decide) (by decide) h survey3_0_7
  · exact survey_exhausts (by decide) (by decide) h survey3_0_8
  · exact survey_exhausts (by decide) (by decide) h survey3_0_9

theorem scheme3_1 : Scheme 3 1 10 10 := by
  have h : (data 3 1).card ≤ 26290 := by
    have h := side_count 3 1 (by decide)
    rw [length3] at h
    exact h
  intro i hi
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact survey_exhausts (by decide) (by decide) h survey3_1_0
  · exact survey_exhausts (by decide) (by decide) h survey3_1_1
  · exact survey_exhausts (by decide) (by decide) h survey3_1_2
  · exact survey_exhausts (by decide) (by decide) h survey3_1_3
  · exact survey_exhausts (by decide) (by decide) h survey3_1_4
  · exact survey_exhausts (by decide) (by decide) h survey3_1_5
  · exact survey_exhausts (by decide) (by decide) h survey3_1_6
  · exact survey_exhausts (by decide) (by decide) h survey3_1_7
  · exact survey_exhausts (by decide) (by decide) h survey3_1_8
  · exact survey_exhausts (by decide) (by decide) h survey3_1_9

theorem scheme3_2 : Scheme 3 2 4 4 := by
  have h : (data 3 2).card ≤ 52579 := by
    have h := joint_count 3
    rw [length3] at h
    exact h
  intro i hi
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact survey_exhausts (by decide) (by decide) h survey3_2_0
  · exact survey_exhausts (by decide) (by decide) h survey3_2_1
  · exact survey_exhausts (by decide) (by decide) h survey3_2_2
  · exact survey_exhausts (by decide) (by decide) h survey3_2_3


end Diffraction.Margin
