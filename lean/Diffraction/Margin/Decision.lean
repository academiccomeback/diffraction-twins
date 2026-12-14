import Diffraction.Margin.Table

set_option autoImplicit false
noncomputable section
namespace Diffraction.Margin
open Returns General AddMonoidAlgebra Finset
open scoped Pointwise


/-! An exact robust decision boundary for each row of the table.
The guarantee is strict. At the boundary two different reports are
compatible with the very same measured spectrum. -/

open scoped Real
variable {r : ℕ}

abbrev Allowed (r : ℕ) := ↥(labels r)

instance allowed_inhabited : Nonempty (Allowed r) :=
  ⟨⟨(false,∅),label_iff.mpr ⟨by simp [Legal],by simp⟩⟩⟩

def light (a : Allowed r) := signalOf a.val
def pristine (a : Allowed r) : Prop := a.val.2 = ∅

def Boundary (r : ℕ) (s : ℝ) : Prop :=
  (∀ a : Allowed r, ∀ y : Grid 6 9 → ℝ, rms y (light a) < s →
    decode (light (r:=r)) pristine y = report pristine a) ∧
  (∃ a b : Allowed r, ∃ y : Grid 6 9 → ℝ, report pristine a ≠ report pristine b ∧
    rms y (light a) = s ∧ rms y (light b) = s)

theorem reports_differ {a b : Allowed r} (h : distinct a.val b.val) :
    report pristine a ≠ report pristine b := by
  have ne : a ≠ b := fun e => h.1 (congrArg Subtype.val e)
  have clean : ¬ (pristine a ∧ pristine b) := fun g => h.2.elim (· g.1) (· g.2)
  by_cases ha : pristine a <;> by_cases hb : pristine b <;> simp_all [report]

theorem rows_bound {u v z : ℤ} (A : Minimum r 0 u) (B : Minimum r 1 v)
    (C : Minimum r 2 z) (hu : z ≤ u) (hv : z ≤ v) (a b : Allowed r)
    (h : distinct a.val b.val) : (z:ℝ) ≤ rms (light a) (light b)^2 := by
  by_cases e : a.val.1 = b.val.1
  · cases g : b.val.1
    · exact (Int.cast_le.mpr hu).trans (A.1 _ _ ⟨a.property,b.property,h,by simp [role,e,g]⟩)
    · exact (Int.cast_le.mpr hv).trans (B.1 _ _ ⟨a.property,b.property,h,by simp [role,e,g]⟩)
  exact C.1 _ _ ⟨a.property,b.property,h,by simp [role,e]⟩

theorem row_boundary {u v z : ℤ} {s : ℝ}
    (A : Minimum r 0 u) (B : Minimum r 1 v) (C : Minimum r 2 z)
    (hu : z ≤ u) (hv : z ≤ v) (hs : 0 ≤ s) (e : (2*s)^2 = (z:ℝ)) :
    Boundary r s := by
  constructor
  · intro a y err
    apply report_nearest _ (nearest_le light y a)
    intro b ne changed
    have dis : distinct a.val b.val := by
      refine ⟨fun eq => ne (Subtype.ext eq),?_⟩
      by_contra! bad
      exact changed bad
    have lb := rows_bound A B C hu hv a b dis
    have t := rms_nonneg (light a) (light b)
    have d : 2*s ≤ rms (light a) (light b) := by nlinarith
    linarith
  · obtain ⟨a,b,h,eq⟩ := C.2
    have sep : rms (signalOf a) (signalOf b) = 2*s := by
      nlinarith [rms_nonneg (signalOf a) (signalOf b)]
    have hmid := rms_midpoint (signalOf a) (signalOf b)
    rw [sep,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hmid
    exact ⟨⟨a,h.1⟩,⟨b,h.2.1⟩,_,reports_differ h.2.2.1,hmid⟩

theorem sharp_thresholds : Boundary 1 2 ∧ Boundary 2 (√2) ∧ Boundary 3 (√2) := by
  have e : (2*√2)^2 = ((8:ℤ):ℝ) := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)];norm_num
  exact ⟨row_boundary minimum1_0 minimum1_1 minimum1_2 (by decide) (by decide)
      (by norm_num) (by norm_num),
    row_boundary minimum2_0 minimum2_1 minimum2_2 (by decide) (by decide) (by positivity) e,
    row_boundary minimum3_0 minimum3_1 minimum3_2 (by decide) (by decide) (by positivity) e⟩

end Diffraction.Margin
