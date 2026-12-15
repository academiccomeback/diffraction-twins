import Diffraction.Family.BinaryRows
import Diffraction.Family.Sparse
import Diffraction.Family.Binomial
import Diffraction.Family.Trinomial

/-! The complete minimum-width column of the finite three-row table. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family
open General Three Packed

theorem finite_alternative {w g : ℕ} {p q : XY} (a : Admissible w g p q)
    (hg : 0 < g) (hg' : g ≤ 11) (hw : w ≤ 7*g+5) :
    matchRows w g (codes w p q) ∨ ((g=10 ∨ g=11) ∧ w=7*g+5) := by
  obtain ⟨s,r⟩ := reduceRows a hg
  obtain ⟨t,h⟩ := r.fits a hg hg' hw
  obtain ⟨u,v,huv⟩ := h.aligned
  rw [r.as_codes]
  by_cases ht : t < 4
  · exact Or.inl (huv.few h binomials trinomials ht)
  · right
    have := h.profile.cases
    omega

theorem finite_width (g : ℕ) (hg : 0 < g) (hg' : g ≤ 11) : W g = 7*g+5 := by
  obtain ⟨p,q,h⟩ := width_attained g
  rcases finite_alternative h hg hg' (width_min (width_example g)) with a|b
  · simp only [matchRows,Bool.and_eq_true,beq_iff_eq] at a
    exact a.1
  · exact b.2

end Diffraction.Family

