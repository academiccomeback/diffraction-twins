import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Integer deductions for the height-three lower bound. The input
equations are the two projected autocorrelations, total population,
and (for the final estimate) the local column-type inequalities. -/
set_option autoImplicit false
namespace Diffraction.Counts

theorem middle_cases {a h c b d e : ℤ} (sum : a+h+c = b+d+e)
    (adj : h*(a+c) = d*(b+e)) : d = h ∨ d = a+c := by
  have eq : (d-h)*(d-(a+c)) = 0 := by linear_combination adj - d*sum
  exact (mul_eq_zero.mp eq).imp sub_eq_zero.mp sub_eq_zero.mp

theorem full_row_inside {w a h c b d e : ℤ}
    (sum : a+h+c = b+d+e) (adj : h*(a+c) = d*(b+e)) (outer : a*c = b*e)
    (nw : b < w) (nm : d < w) (ne : e < w) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (full : a = w ∨ h = w ∨ c = w) : h = w := by
  have alt : d = h → b = a ∨ b = c := by
    intro hd
    have eq : (b-a)*(b-c) = 0 := by linear_combination outer - b*sum - b*hd
    exact (mul_eq_zero.mp eq).imp sub_eq_zero.mp sub_eq_zero.mp
  rcases middle_cases sum adj with hd|hd
  · rcases alt hd with hb|hb <;> omega
  · omega

theorem projected_counts {w a c b d e : ℤ} (sum : a+w+c = b+d+e)
    (adj : w*(a+c) = d*(b+e)) (gap : d < w) : d = a+c ∧ b+e = w := by
  rcases middle_cases sum adj with hw|hd
  · omega
  · exact ⟨hd,by omega⟩

theorem column_identities {w n0 n1 n2 n3 n4 n5 n6 n7 a c d : ℤ}
    (total : n0+n1+n2+n3+n4+n5+n6+n7 = w)
    (outer : n1+n3+n5+n7+n4+n5+n6+n7 = w)
    (middle : d = n2+n3+n6+n7)
    (live : d = a+c)
    (pairs : a+c = n3+n6+2*n7) :
    n2 = n7 ∧ n5 = n0 ∧ d = w-2*n0-(n1+n4) := by omega

/-- The last inequality on the input is the parity obstruction.
Output is the squared form of w >= 4g+2+sqrt(8g(g+1)). -/
theorem lower {w a c e g r k : ℤ}
    (hg : 1 ≤ g) (pos : 0 ≤ a+c) (small : 2*e ≤ w)
    (fac : a*c = (w-e)*e) (row : a+c = w-2*g-r)
    (hr : 0 ≤ r) (hk : 0 ≤ k) (minority : g+k ≤ e) (parity : 2 ≤ r+2*k) :
    0 ≤ w-4*g-2 ∧ 8*g*(g+1) ≤ (w-4*g-2)^2 := by
  have mid : 4*e*(w-e) ≤ (a+c)^2 := by nlinarith [sq_nonneg (a-c)]
  have bound : 4*g*(w-g) ≤ (w-2*g-2)^2 := by
    rcases le_or_gt 2 r with large|smallr
    · have h1 := mul_nonneg (show 0 ≤ e-g by omega) (show 0 ≤ w-e-g by omega)
      have h2 := mul_nonneg (show 0 ≤ (w-2*g-2)-(a+c) by omega)
        (show 0 ≤ (w-2*g-2)+(a+c) by omega)
      nlinarith
    · have h1 := mul_nonneg (show 0 ≤ e-(g+1) by omega) (show 0 ≤ w-e-(g+1) by omega)
      have h2 := mul_nonneg (show 0 ≤ (w-2*g)-(a+c) by omega)
        (show 0 ≤ (w-2*g)+(a+c) by omega)
      nlinarith
  have final : 8*g*(g+1) ≤ (w-4*g-2)^2 := by nlinarith
  refine ⟨?_,final⟩
  have low : w ≥ 2*g+2 := by omega
  by_contra hn
  have ht := mul_nonneg (show 0 ≤ w-2*g-2 by omega) (show 0 ≤ 6*g+2-w by omega)
  nlinarith [sq_nonneg g]

#print axioms full_row_inside
#print axioms projected_counts
#print axioms column_identities
#print axioms lower
end Diffraction.Counts
