import Diffraction.Family.State

/-! Remove powers of the horizontal variable. Matching end columns forces the
entire unused width into one of the factors. -/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Family.Packed
open Polynomial

theorem refl_shift (p : F) {i n : ℕ} (hi : i ≤ n) :
    reflect (p.natDegree+n) (p*X^i) = reflect p.natDegree p * X^(n-i) := by
  rw [reflect_mul _ _ le_rfl (by rwa [natDegree_X_pow] : (X^i : F).natDegree ≤ n),
    reflect_monomial, revAt_le hi]

theorem refl_extra (p : F) (n : ℕ) :
    reflect (p.natDegree+n) p = reflect p.natDegree p * X^n := by
  simpa using refl_shift p (Nat.zero_le n)

theorem weight_shift (p : F) (i : ℕ) : weight (p*X^i) = weight p := by
  rw [← weight_reflect _ (p.natDegree+i), refl_shift _ le_rfl]
  simp

theorem refl_low {p : F} (hp : p ≠ 0) : (reflect p.natDegree p).coeff 0 ≠ 0 := by
  rw [coeff_reflect, revAt_zero, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hp

theorem refl_deg {p : F} (hp : p.coeff 0 ≠ 0) :
    (reflect p.natDegree p).natDegree = p.natDegree := by
  refine le_antisymm (reflect_le le_rfl) (le_natDegree_of_ne_zero ?_)
  rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]
  exact hp

theorem strip {p : F} {d : ℕ} (hn : p ≠ 0) (h : p.natDegree ≤ d) :
    ∃ u : F, ∃ i r : ℕ, u.coeff 0 ≠ 0 ∧ p=u*X^i ∧ d=u.natDegree+r ∧ i ≤ r := by
  let a := reflect p.natDegree p
  have ha : a.natDegree ≤ p.natDegree := reflect_le le_rfl
  have hn' : a ≠ 0 := by
    intro e
    exact refl_low hn (by change a.coeff 0=0; rw [e, coeff_zero])
  refine ⟨reflect a.natDegree a, p.natDegree-a.natDegree, d-a.natDegree,
    refl_low hn', ?_, ?_, by omega⟩
  · rw [← refl_extra, Nat.add_sub_of_le ha]
    exact reflect_reflect.symm
  · rw [refl_deg (refl_low hn)]
    change d=a.natDegree+(d-a.natDegree)
    omega

inductive Origin (s : State) (u v : F) : Prop where
  | left (i r : ℕ) : s.u=u*X^i → s.v=v → s.d=u.natDegree+r → s.e=v.natDegree →
    i ≤ r → Origin s u v
  | right (i r : ℕ) : s.u=u → s.v=v*X^i → s.d=u.natDegree → s.e=v.natDegree+r →
    i ≤ r → Origin s u v

structure Aligned (s : State) (u v : F) : Prop where
  hu : u.coeff 0 ≠ 0
  hv : v.coeff 0 ≠ 0
  shift : Origin s u v

def sparse (u v : F) := u * reflect v.natDegree v

private theorem head_or {x y u v : F} {w : ℕ} (hw : 0 < w) (h : x*v+u*y=bar w)
    (hv : v.coeff 0=0) : u.coeff 0 ≠ 0 := by
  have e := congrArg (fun p : F => p.coeff 0) h
  intro hu
  simp [coeff_mul, hv, hu, bar_coeff, hw] at e

theorem State.Fits.aligned {s : State} {w g t : ℕ} (h : s.Fits w g t) :
    ∃ u v : F, Aligned s u v := by
  have wp := h.width
  have gp := h.profile.gpos
  have hne : s.u*s.v ≠ 0 := by
    intro e
    have ho := h.oddP
    simp [P,weight,e] at ho
    omega
  obtain ⟨nu,nv⟩ := mul_ne_zero_iff.mp hne
  by_cases hv : s.v.coeff 0=0
  · have hu := head_or (by omega) h.full hv
    have hd : s.u.natDegree = s.d := by
      have hv' : s.rev.v.coeff 0=0 := by simp [State.rev, ← h.endpoints, hv]
      have high := head_or (by omega) h.reversed.full hv'
      rw [State.rev, coeff_reflect, revAt_zero] at high
      exact le_antisymm h.hu (le_natDegree_of_ne_zero high)
    obtain ⟨v,i,r,h₀,hv',he,hi⟩ := strip nv h.hv
    exact ⟨s.u,v,hu,h₀,.right i r rfl hv' hd.symm he hi⟩
  · have he : s.v.natDegree = s.e := le_antisymm h.hv
      (le_natDegree_of_ne_zero (by rw [← h.endpoints]; exact hv))
    obtain ⟨u,i,r,h₀,hu',hd,hi⟩ := strip nu h.hu
    exact ⟨u,s.v,h₀,hv,.left i r hu' rfl hd he.symm hi⟩

namespace Aligned
variable {s : State} {u v : F} (h : Aligned s u v)
include h

theorem nu : u ≠ 0 := by
  intro e
  exact h.hu (by rw [e,coeff_zero])

theorem nv : v ≠ 0 := by
  intro e
  exact h.hv (by rw [e,coeff_zero])

theorem reversed : Aligned s.rev (reflect u.natDegree u) (reflect v.natDegree v) := by
  refine ⟨refl_low h.nu, refl_low h.nv, ?_⟩
  cases h.shift with
  | left i r a b d e hi =>
    apply Origin.left (r-i) r
    · simp only [State.rev, a, d, refl_shift u hi]
    · simp only [State.rev, b, e]
    · simp only [State.rev, refl_deg h.hu, d]
    · simp only [State.rev, refl_deg h.hv, e]
    · omega
  | right i r a b d e hi =>
    apply Origin.right (r-i) r
    · simp only [State.rev, a, d]
    · simp only [State.rev, b, e, refl_shift v hi]
    · simp only [State.rev, refl_deg h.hu, d]
    · simp only [State.rev, refl_deg h.hv, e]
    · omega

theorem sparse_reversed :
    sparse (reflect u.natDegree u) (reflect v.natDegree v) =
    reflect (u.natDegree+v.natDegree) (sparse u v) := by
  rw [sparse,sparse, refl_deg h.hv, reflect_reflect, reflect_mul _ _ le_rfl (reflect_le le_rfl),
    reflect_reflect]

theorem degrees : u.natDegree + v.natDegree ≤ s.d+s.e := by
  cases h.shift <;> omega

theorem weights : weight s.P = weight (u*v) ∧ weight s.T = weight (sparse u v) := by
  unfold State.P State.T sparse
  cases h.shift with
  | left i r a b d e hi =>
    rw [a,b,e,mul_right_comm u,weight_shift,mul_right_comm u,weight_shift]
    constructor <;> rfl
  | right i r a b d e hi =>
    rw [a,b,e,refl_shift _ hi,← mul_assoc,weight_shift,← mul_assoc,weight_shift]
    constructor <;> rfl

theorem sparse_degree : (sparse u v).natDegree = u.natDegree + v.natDegree := by
  have hn : reflect v.natDegree v ≠ 0 := by
    intro e
    exact refl_low h.nv (by rw [e,coeff_zero])
  rw [sparse,natDegree_mul h.nu hn,refl_deg h.hv]

theorem sparse_low : (sparse u v).coeff 0 ≠ 0 := by
  simpa [sparse,coeff_mul] using mul_ne_zero h.hu (refl_low h.nv)

theorem sparse_high : (sparse u v).coeff (u.natDegree+v.natDegree) ≠ 0 := by
  have e := h.reversed.sparse_low
  rw [h.sparse_reversed, coeff_reflect, revAt_zero] at e
  exact e

theorem first_weight : u.natDegree + v.natDegree + 1 ≥ weight s.P := by
  have he : (u*v).support ⊆ Finset.range (u.natDegree+v.natDegree+1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans natDegree_mul_le))
  rw [h.weights.1,weight]
  exact (Finset.card_le_card he).trans (by rw [Finset.card_range])

