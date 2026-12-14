import Diffraction.Margin.Metric
import Diffraction.Margin.Certificates

set_option autoImplicit false
noncomputable section
namespace Diffraction.Margin
open Returns General AddMonoidAlgebra Finset
open scoped Pointwise


/-! Every table entry on page 20 is both a lower bound and attained.
The entries give the square of the RMS over all 187 sampled values. -/

def Minimum (r m : ℕ) (v : ℤ) : Prop :=
  (∀ a b, compareAt r m a b → (v:ℝ) ≤ rms (signalOf a) (signalOf b) ^ 2) ∧
  (∃ a b, compareAt r m a b ∧ rms (signalOf a) (signalOf b) ^ 2 = (v:ℝ))

variable {r m : ℕ} {v : ℤ}

theorem minimum_of_checks (lo : ∀ a b, compareAt r m a b → v ≤ cost a b)
    (a b : Candidate) (ok : compareAt r m a b) (hi : checkCost a b = v) : Minimum r m v := by
  constructor
  · intro c e h
    rw [rms_cost h.1 h.2.1]
    exact Int.cast_le.mpr (lo c e h)
  · exact ⟨a,b,ok,by rw [rms_cost ok.1 ok.2.1,exact_cost ok.1 ok.2.1,hi]⟩

theorem extend_compare {s : ℕ} (hrs : r ≤ s) {a b : Candidate} (h : compareAt r m a b) :
    compareAt s m a b :=
  ⟨extend_radius hrs h.1,extend_radius hrs h.2.1,h.2.2⟩

theorem minimum_at_two (high : Minimum 3 m v) (a b : Candidate)
    (ok : compareAt 2 m a b) (eq : checkCost a b = v) : Minimum 2 m v := by
  refine ⟨fun x y h => high.1 x y (extend_compare (by decide) h),a,b,ok,?_⟩
  rw [rms_cost ok.1 ok.2.1,exact_cost ok.1 ok.2.1,eq]

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

theorem minimum1_0 : Minimum 1 0 28 := by
  refine minimum_of_checks (fun _ _ h => bound_from_scheme (by decide) (by decide)
    (by decide) scheme1_0 h) (false,{15}) (false,{3}) ?_ ?_
  · rw [compareAt,label_iff,label_iff]
    unfold Legal distinct role
    decide +kernel
  · decide +kernel

theorem minimum1_1 : Minimum 1 1 24 := by
  refine minimum_of_checks (fun _ _ h => bound_from_scheme (by decide) (by decide)
    (by decide) scheme1_1 h) (true,{44}) (true,{32}) ?_ ?_
  · rw [compareAt,label_iff,label_iff]
    unfold Legal distinct role
    decide +kernel
  · decide +kernel

theorem minimum1_2 : Minimum 1 2 16 := by
  refine minimum_of_checks (fun _ _ h => bound_from_scheme (by decide) (by decide)
    (by decide) scheme1_2 h) (false,{26}) (true,{26}) ?_ ?_
  · rw [compareAt,label_iff,label_iff]
    unfold Legal distinct role
    decide +kernel
  · decide +kernel

theorem minimum3_0 : Minimum 3 0 20 := by
  refine minimum_of_checks (fun _ _ h => bound_from_scheme (by decide) (by decide)
    (by decide) scheme3_0 h) (false,{20,32}) (false,{8,44}) ?_ ?_
  · rw [compareAt,label_iff,label_iff]
    unfold Legal distinct role
    decide +kernel
  · decide +kernel

theorem minimum3_1 : Minimum 3 1 20 := by
  refine minimum_of_checks (fun _ _ h => bound_from_scheme (by decide) (by decide)
    (by decide) scheme3_1 h) (true,{27,45}) (true,{27,33}) ?_ ?_
  · rw [compareAt,label_iff,label_iff]
    unfold Legal distinct role
    decide +kernel
  · decide +kernel

theorem minimum3_2 : Minimum 3 2 8 := by
  refine minimum_of_checks (fun _ _ h => bound_from_scheme (by decide) (by decide)
    (by decide) scheme3_2 h) (false,{0,47}) (true,{0,47}) ?_ ?_
  · rw [compareAt,label_iff,label_iff]
    unfold Legal distinct role
    decide +kernel
  · decide +kernel

theorem minimum2_0 : Minimum 2 0 20 := by
  apply minimum_at_two minimum3_0 (false,{20,32}) (false,{8,44})
  · rw [compareAt,label_iff,label_iff]
    unfold Legal distinct role
    decide +kernel
  · decide +kernel

theorem minimum2_1 : Minimum 2 1 20 := by
  apply minimum_at_two minimum3_1 (true,{27,45}) (true,{27,33})
  · rw [compareAt,label_iff,label_iff]
    unfold Legal distinct role
    decide +kernel
  · decide +kernel

theorem minimum2_2 : Minimum 2 2 8 := by
  apply minimum_at_two minimum3_2 (false,{0,47}) (true,{0,47})
  · rw [compareAt,label_iff,label_iff]
    unfold Legal distinct role
    decide +kernel
  · decide +kernel

theorem table :
    (Minimum 1 0 28 ∧ Minimum 1 1 24 ∧ Minimum 1 2 16) ∧
    (Minimum 2 0 20 ∧ Minimum 2 1 20 ∧ Minimum 2 2 8) ∧
    (Minimum 3 0 20 ∧ Minimum 3 1 20 ∧ Minimum 3 2 8) :=
  ⟨⟨minimum1_0,minimum1_1,minimum1_2⟩,⟨minimum2_0,minimum2_1,minimum2_2⟩,
    ⟨minimum3_0,minimum3_1,minimum3_2⟩⟩

end Diffraction.Margin
