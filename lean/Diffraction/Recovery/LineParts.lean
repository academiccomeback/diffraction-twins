import Diffraction.Recovery.FEMLines
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Integration by parts on closed coordinate segments

The linewise integral representation gives an absolutely continuous
representative. Its derivative agrees almost everywhere with the
specified derivative, independently of values outside the segment.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Filter Topology

variable {f g d e : ℝ → ℝ}

def primitive (c : ℝ) (d : ℝ → ℝ) (t : ℝ) : ℝ := c + ∫ x in (0:ℝ)..t, d x

theorem Along.interval (h : Along f d) : IntervalIntegrable d volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr h.1

theorem Along.value {t : ℝ} (h : Along f d) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f t = primitive (f 0) d t := by
  rw [primitive,h.2 t ht,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le ht.1]

theorem Along.ac (h : Along f d) : AbsolutelyContinuousOnInterval (primitive (f 0) d) 0 1 :=
  (LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval.add
    (h.interval.absolutelyContinuousOnInterval_intervalIntegral (by simp))

theorem Along.continuous (h : Along f d) : ContinuousOn f (Set.Icc 0 1) := by
  have hh := h.ac.continuousOn
  rw [Set.uIcc_of_le zero_le_one] at hh
  exact hh.congr fun _ hx => h.value hx

theorem Along.primitive_derivative (h : Along f d) :
    ∀ᵐ t ∂edge, HasDerivAt (primitive (f 0) d) (d t) t := by
  have he := h.interval.ae_hasDerivAt_integral
  rw [Set.uIcc_of_le zero_le_one] at he
  filter_upwards [edge_ae,ae_restrict_of_ae he] with t ht hd
  exact (hd ht 0 ⟨le_rfl,zero_le_one⟩).const_add (f 0)

theorem edge_interior : ∀ᵐ t ∂edge, t ∈ Set.Ioo (0:ℝ) 1 := by
  rw [edge,← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem Along.derivative (h : Along f d) : ∀ᵐ t ∂edge, HasDerivAt f (d t) t := by
  filter_upwards [edge_interior,h.primitive_derivative] with t ht hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact h.value (Set.Ioo_subset_Icc_self hx)

theorem Along.parts (hf : Along f d) (hg : Along g e) :
    (∫ x, d x*g x ∂edge) + (∫ x, f x*e x ∂edge) = f 1*g 1 - f 0*g 0 := by
  have h := hf.ac.integral_mul_deriv_eq_deriv_mul hg.ac
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    ← hf.value (t := 1) ⟨zero_le_one,le_rfl⟩, ← hg.value (t := 1) ⟨zero_le_one,le_rfl⟩,
    ← hf.value (t := 0) ⟨le_rfl,zero_le_one⟩, ← hg.value (t := 0) ⟨le_rfl,zero_le_one⟩] at h
  rw [add_comm, ← eq_sub_iff_add_eq]
  calc
    _ = ∫ x, primitive (f 0) d x * deriv (primitive (g 0) e) x ∂edge := by
      apply integral_congr_ae
      filter_upwards [edge_ae,hg.primitive_derivative] with t ht hd
      rw [hf.value ht,hd.deriv]
    _ = _ := by
      rw [show (∫ x, primitive (f 0) d x * deriv (primitive (g 0) e) x ∂edge) = _ from h]
      congr 1
      apply integral_congr_ae
      filter_upwards [edge_ae,hf.primitive_derivative] with t ht hd
      rw [hg.value ht,hd.deriv]

end Diffraction.Continuum

