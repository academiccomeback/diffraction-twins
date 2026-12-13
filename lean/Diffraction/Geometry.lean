import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local estimates for the cross tile in dimension at most three.
Coordinates are integer cell indices. At each endpoint a coordinate is
either in the central third (flag 0) or in an outer third (flag 1).
No endpoint can have two flags. -/
set_option autoImplicit false
namespace Diffraction.Geometry

theorem offset {m u v i j : ℤ}
    (hu : (i=0 ∧ m ≤ u ∧ u < 2*m) ∨ (i=1 ∧ 0 ≤ u ∧ u < 3*m))
    (hv : (j=0 ∧ m ≤ v ∧ v < 2*m) ∨ (j=1 ∧ 0 ≤ v ∧ v < 3*m)) :
    u-v ≤ m*(1+i+j)-1 := by
  rcases hu with ⟨rfl,h1,h2⟩|⟨rfl,h1,h2⟩ <;>
    rcases hv with ⟨rfl,h3,h4⟩|⟨rfl,h3,h4⟩ <;> linarith

theorem coordinate {m k q d t u v : ℤ} (hm : 0 < m) (qr : k < m*(q+1))
    (small : 3*m*d + v-u ≤ k+1) (os : u-v ≤ m*(1+t)-1) :
    3*d ≤ q+1+t := by
  by_contra no
  have := mul_le_mul_of_nonneg_left (show q+2+t ≤ 3*d by omega) hm.le
  nlinarith

/-- d,e,f are absolute differences of coarse coordinates. q=floor(k/m)
for k empty fine sites between consecutive occupied sites. This also
holds in dimension two by taking f and z zero. -/
theorem pullback {d e f q x y z : ℤ}
    (p : 3*d ≤ q+1+x) (r : 3*e ≤ q+1+y) (s : 3*f ≤ q+1+z)
    (flags : x+y+z ≤ 2) : d+e+f ≤ q+1 := by omega

theorem cost {m k q d e f : ℤ} (hm : 0 < m) (qr : m*q ≤ k)
    (steps : d+e+f ≤ q+1) : m*(d+e+f-1) ≤ k :=
  (mul_le_mul_of_nonneg_left (by omega : d+e+f-1 ≤ q) hm.le).trans qr

#print axioms offset
#print axioms coordinate
#print axioms pullback
#print axioms cost
end Diffraction.Geometry
