import Diffraction.Recovery.VolumeReports

/-!
# Audit of the recorded solves

The archive has one row per design, mesh and material contrast. We
check that every requested pair occurs exactly in the stated order,
that the reported maxima have the stated scales and that every stored
ratio agrees with its two recorded energies to 10⁻¹¹. These checks
concern the recorded data. They make no assumption about the accuracy
of the underlying solver when bounding the discrete minima.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Volume.Reports

def expected (model : Model) (count : ℕ) : List (Model × ℕ × ℕ) :=
  (List.range count).flatMap fun k => (List.range 7).map fun e => (model,2^k,e)

theorem sweep :
    reports.map (fun t => (t.model,t.mesh,t.exponent)) =
      expected .strip 7 ++ expected .repeater 6 ++ expected .plane 7 ++ expected .long 5 ∧
    reports.length = 175 ∧ reports.length*2 = 350 := by
  decide +kernel

theorem maxima :
    (reports.map Report.currentError).max? = some 339437713132660720000000000 ∧
    (reports.map Report.residual).max? = some 1798561299892753600 := by
  decide +kernel

def valid (t : Report) : Bool := decide (
  t.currentError < 34*10^25 ∧ t.residual < 19*10^17 ∧ 0 < t.energyB ∧
  t.quotient*t.energyB < t.energyA*10^32 + t.energyB*10^21 ∧
  t.energyA*10^32 < t.quotient*t.energyB + t.energyB*10^21)

theorem verified : reports.all valid = true := by decide +kernel

theorem diagnostics {t : Report} (ht : t ∈ reports) :
    (t.currentError : ℝ)/10^32 < 3.4/10^6 ∧
    (t.residual : ℝ)/10^32 < 1.9/10^14 ∧
    |(t.quotient : ℝ)/10^32 - (t.energyA : ℝ)/t.energyB| < 1/10^11 := by
  have h := List.all_eq_true.mp verified t ht
  rw [valid,decide_eq_true_eq] at h
  obtain ⟨he,hr,hb,hq,hq'⟩ := h
  have he' : (t.currentError:ℝ) < 34*10^25 := by exact_mod_cast he
  have hr' : (t.residual:ℝ) < 19*10^17 := by exact_mod_cast hr
  have hb' : 0 < (t.energyB:ℝ) := by exact_mod_cast hb
  have hx : (t.quotient:ℝ)*t.energyB < (t.energyA:ℝ)*10^32 + (t.energyB:ℝ)*10^21 := by
    exact_mod_cast hq
  have hy : (t.energyA:ℝ)*10^32 < (t.quotient:ℝ)*t.energyB + (t.energyB:ℝ)*10^21 := by
    exact_mod_cast hq'
  refine ⟨by linarith,by linarith,?_⟩
  rw [abs_lt]
  constructor <;> field_simp <;> linarith

end Diffraction.Volume.Reports

