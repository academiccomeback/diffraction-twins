import Diffraction.Recovery.EditLags
import Diffraction.Recovery.Residue

/-!
# One frequency for all single edits

An additive index separates the signed displacement box. A real frequency
with that index as its phase multiplier works for every pair of edits,
simultaneously. No finite-precision robustness is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery
open AddMonoidAlgebra Finset
open Diffraction.Routing (Face Cross box mem_box)
open scoped ComplexConjugate Real

variable {D : Type*} [Fintype D]

/-- At one selected frequency, an even integral spectrum whose coefficients
have magnitude at most four can vanish only if every coefficient is zero. -/
theorem detector_zero {p : Mask D} (hsym : invert p = p)
    (hsmall : ∀ u, ∃ n : ℤ, p.coeff u = n ∧ |n| ≤ 4)
    (j : Site D →+ ℤ)
    (hinj : Set.InjOn j ↑(insert (0 : Site D) p.coeff.support))
    {θ : ℝ} (hc : Real.cos θ = 1/16) {k : Frequency D}
    (hphase : ∀ u, phasor k u = Complex.exp ((j u : ℂ) * ((θ:ℂ) * Complex.I)))
    (he : evaluate k p = 0) :
    p = 0 := by
  choose c hcoeff hbound using hsmall
  have hs (u : Site D) : p.coeff (-u) = p.coeff u := by
    rw [← invert_coeff,hsym]
  let S := p.coeff.support
  let T := S.filter (fun u => j u ≠ 0)
  let P := T.filter (fun u => 0 < j u)
  let N := T.filter (fun u => ¬0 < j u)
  have hS (u : Site D) : -u ∈ S ↔ u ∈ S := by simp only [S,Finsupp.mem_support_iff,hs]
  have hPN (u : Site D) : -u ∈ N ↔ u ∈ P := by
    simp only [P,N,T,mem_filter,hS,map_neg]
    by_cases hu : u ∈ S <;> simp [hu]
    omega
  have hNP (u : Site D) : -u ∈ P ↔ u ∈ N := by rw [← hPN,neg_neg]
  have hP (u : Site D) (hu : u ∈ P) : u ∈ S ∧ 0 < j u := by
    rw [show P = T.filter (fun u => 0 < j u) from rfl,mem_filter] at hu
    exact ⟨(mem_filter.mp hu.1).1,hu.2⟩
  have hzero (u : Site D) (hu : u ∈ S) (hj : j u = 0) : u = 0 :=
    hinj (mem_insert_of_mem hu) (mem_insert_self _ _) (hj.trans (map_zero j).symm)
  let f := fun u : Site D => (p.coeff u : ℂ) * phasor k u
  have hc0 : (∑ u ∈ S with j u = 0, f u) = (c 0 : ℂ) := by
    rw [sum_eq_single 0]
    · simp [f,phasor,hcoeff]
    · intro u hu hne
      obtain ⟨hu,hj⟩ := mem_filter.mp hu
      exact False.elim (hne (hzero u hu hj))
    · intro h
      have hz : p.coeff 0 = 0 := Finsupp.notMem_support_iff.mp
        (fun hm => h (mem_filter.mpr ⟨hm,map_zero _⟩))
      simp [f,hz]
  have hneg : ∑ u ∈ N, f u = ∑ u ∈ P, f (-u) := by
    symm
    exact sum_bij' (fun u _ => -u) (fun u _ => -u)
      (fun u hu => (hPN u).mpr hu) (fun u hu => (hNP u).mpr hu)
      (fun u _ => neg_neg u) (fun u _ => neg_neg u) (fun _ _ => rfl)
  have hpair : (c 0 : ℂ) + ∑ u ∈ P, (f u + f (-u)) = 0 := by
    rw [sum_add_distrib, ← hneg, ← hc0]
    rw [show (∑ u ∈ P, f u) + ∑ u ∈ N, f u = ∑ u ∈ T, f u from
      sum_filter_add_sum_filter_not T (fun u => 0 < j u) f]
    exact (sum_filter_add_sum_filter_not S (fun u => j u = 0) f).trans he
  by_cases hne : P.Nonempty
  · have hz : (↑(8 : ℤ) : ℂ) * (root θ + conj (root θ)) = 1 := by
      rw [Complex.add_conj,root,Complex.exp_ofReal_mul_I_re,hc]
      norm_num
    exfalso
    let index := fun u => (j u).toNat
    have hpos (u : Site D) (hu : u ∈ P) : 0 < index u :=
      by unfold index; have := (hP u hu).2; omega
    have hi : Set.InjOn index ↑P := by
      intro u hu v hv heq
      have hu' := hP u hu
      have hv' := hP v hv
      apply hinj (mem_insert_of_mem hu'.1) (mem_insert_of_mem hv'.1)
      unfold index at heq
      omega
    have hn (u : Site D) (hu : u ∈ P) : c u ≠ 0 ∧ |c u| < 8 := by
      have h := Finsupp.mem_support_iff.mp (hP u hu).1
      rw [hcoeff] at h
      exact ⟨fun heq => h (by rw [heq,Int.cast_zero]), (hbound u).trans_lt (by decide)⟩
    apply leading_residue P hne index hpos hi c (c 0) hn (root_norm θ) hz
    refine Eq.trans ?_ hpair
    apply congrArg ((c 0 : ℂ) + ·)
    refine sum_congr rfl fun u hu => ?_
    have hz' : phasor k u = root θ ^ index u := by
      unfold index
      rw [hphase,root, ← Complex.exp_nat_mul, ← Int.cast_natCast,
        Int.toNat_of_nonneg (hP u hu).2.le]
    unfold f
    rw [hs]
    simp only [hcoeff,phasor_neg,hz',map_pow,Complex.ofReal_intCast,mul_add]
  · have hP0 : P = ∅ := not_nonempty_iff_eq_empty.mp hne
    have h0 : c 0 = 0 := by simpa [hP0] using hpair
    apply AddMonoidAlgebra.ext
    ext u
    by_cases hu : u ∈ S
    · by_cases hj : j u = 0
      · rw [hzero u hu hj,hcoeff,h0,Int.cast_zero,coeff_zero]
        rfl
      have ht : u ∈ T := mem_filter.mpr ⟨hu,hj⟩
      by_cases hp : 0 < j u
      · exact False.elim (hne ⟨u,mem_filter.mpr ⟨ht,hp⟩⟩)
      exact False.elim (hne ⟨-u,(hNP u).mpr (mem_filter.mpr ⟨ht,hp⟩)⟩)
    exact Finsupp.notMem_support_iff.mp hu

variable [DecidableEq D] {A B : Routing.Mask D} {w : Site D} {i : D}

/-- A sufficient phase formula shared by the two- and three-dimensional
rectangular detectors. -/
theorem detector_separates (j : Site D →+ ℤ)
    (hw : ∀ i, 0 < w i)
    (hinj : Set.InjOn j {u | SignedRange w u})
    {θ : ℝ} (hc : Real.cos θ = 1/16) {k : Frequency D}
    (hphase : ∀ u, phasor k u = Complex.exp ((j u : ℂ) * ((θ:ℂ) * Complex.I)))
    (h : Routing.Homometric A B)
    (hA : Cross i Face w A) (hB : ¬ Cross i Face w B)
    (ha : A ⊆ box w) (hb : B ⊆ box w)
    {x y : Site D} (hx : x ∈ box w) (hy : y ∈ box w) :
    power (toggle (sites A) x) k ≠ power (toggle (sites B) y) k := by
  intro he
  obtain ⟨k',hk'⟩ := single_edit_separates x y h hA hB hb
  apply hk'
  apply power_eq_iff.mpr
  apply sub_eq_zero.mp
  apply detector_zero _ (difference_bound (sites_binary A) (sites_binary B)
    (power_eq_iff.mp (sites_power_iff.mpr h)) x y) j _ hc hphase
  · rw [map_sub,evaluate_correlation,evaluate_correlation,he,sub_self]
  · simp only [map_sub,invert_correlation]
  · apply hinj.mono
    intro z hz
    rcases mem_insert.mp hz with he | hz
    · subst z
      exact fun a => ⟨neg_lt_zero.mpr (hw a),hw a⟩
    exact difference_inside (toggle_inside ha hx) (toggle_inside hb hy) hz

end Diffraction.Recovery
