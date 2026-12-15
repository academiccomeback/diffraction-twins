import Diffraction.Family.Fast

/-! Bound the memory needed by individual decisions by assigning the
normalized first factors to disjoint residue classes. -/
set_option autoImplicit false
namespace Diffraction.Family.Packed.Fast
open Polynomial

def cell (n i : ℕ) : Test := fun d e u v =>
  if (u % n == i) then tryFour d e u v else true

def CheckedCell (n d j k i : ℕ) : Prop :=
  ∃ a b, pass (cell n i) d j k a b

theorem tiled {d j k n : ℕ} (hn : 0 < n) (hh : Band (CheckedCell n d j k) 0 n) :
    Quad d j k := by
  intro s w g u v hf ha hd hj hjk hkd hs
  have hw := hf.width
  have hb := hf.bound
  have hw' := ha.degrees
  have hp : (u*v).natDegree ≤ d := natDegree_mul_le.trans hd.ge
  have hwgt : wt (code (u*v))=4*g+4 := by
    rw [code_wt _ (by omega)]
    exact ha.weights.1.symm.trans hf.oddP
  have hg : (g=10 ∨ g=11) ∧ w=7*g+5 := by have := hf.profile.cases; omega
  have he : candidate d (code (u*v)) := by
    rw [candidate, hwgt]
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    omega
  have ht : code (sparse u v)=target 4 d j k := by simp [hs,four,code_add,target]
  have he' : candidate d (code (u*reflect (reflect v.natDegree v).natDegree (reflect v.natDegree v))) := by
    rw [refl_deg ha.hv,reflect_reflect]
    exact he
  obtain ⟨a,b,h⟩ := hh (code u % n) (Nat.zero_le _) (Nat.mod_lt _ hn)
  have h' := passed h ht he'
  rw [refl_deg ha.hv, reflect_reflect] at h'
  split at h'
  · rename_i eq
    have ew : (if wt (code (u*v)) == 44 then 75 else 82) = w := by
      rw [hwgt]
      split <;> simp_all only [beq_iff_eq] <;> omega
    rw [ew,← ht] at h'
    have hdvd := selfDvd hf ha (j := j) (k := k) (by rwa [← hd])
      ((beq_iff_eq.mp eq).trans hd)
    exact (excludes_ok (by omega) (by omega) (by omega) (by omega)
      (ha.sparse_degree.trans hd.symm) hp hdvd h').elim
  · simp only [cell,beq_self_eq_true,if_true] at h'
    exact try_ok ha hf h'


