import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact factor identities for the wire/gap pair. The optional multiplier
represents a tile or an array common to both masks. -/
set_option autoImplicit false
namespace Diffraction.Optics

section
variable {R : Type*} [CommSemiring R]

def u (x y : R) := x^2+x^8+y*(1+x+x^4+x^7+x^8)
def v (x y : R) := 1+x^2+y*x^3
def vr (x y : R) := 1+y*(x+x^3)
def wire (x y : R) :=
  (x^2+x^4+x^8+x^10) +
  y*(1+x+x^2+x^3+x^4+x^5+x^6+x^7+x^8+x^9+x^10+x^11) +
  y^2*(x^3+x^4+x^7+x^10+x^11)
def gap (x y : R) :=
  (x^2+x^8) +
  y*(1+x+x^3+x^4+x^5+x^7+x^8+x^9+x^11) +
  y^2*(x+x^2+x^3+x^4+x^5+x^7+x^8+x^9+x^10+x^11)

theorem wire_factor (x y : R) : wire x y = u x y * v x y := by
  unfold wire u v
  ring
theorem gap_factor (x y : R) : gap x y = u x y * vr x y := by
  unfold gap u vr
  ring

theorem reflected {x y a b : R} (hx : x*a = 1) (hy : y*b = 1) :
    vr x y = x^3*y*v a b := by
  unfold vr v
  calc
    _ = x^3*y + x*y*(x*a)^2 + (y*b)*(x*a)^3 := by rw [hx,hy]; ring
    _ = _ := by ring

theorem equal_power {x y a b : R} (hx : x*a = 1) (hy : y*b = 1) (t tr : R) :
    (wire x y * t)*(wire a b * tr) = (gap x y * t)*(gap a b * tr) := by
  rw [wire_factor,wire_factor,gap_factor,gap_factor,reflected hx hy,
    reflected ((mul_comm a x).trans hx) ((mul_comm b y).trans hy)]
  conv =>
    lhs
    rw [← mul_one ((u x y * v x y * t) * (u a b * v a b * tr)),
        ← show (x*a)^3*(y*b) = 1 by rw [hx,hy]; ring]
  ring

theorem stretched {x y a b : R} (hx : x*a = 1) (hy : y*b = 1)
    (s r : ℕ) (t tr : R) :
    (wire (x^s) (y^r) * t)*(wire (a^s) (b^r) * tr) =
      (gap (x^s) (y^r) * t)*(gap (a^s) (b^r) * tr) :=
  equal_power (by rw [← mul_pow,hx,one_pow]) (by rw [← mul_pow,hy,one_pow]) t tr
end

-- Difference vectors cannot alias in the padded index used by Concrete.
theorem split_digit {x y p q b : ℤ} (pos : 0 < b) (lo : -b < x-y) (hi : x-y < b)
    (h : x+b*p = y+b*q) : x = y ∧ p = q := by
  have eq : p = q := by
    rcases lt_trichotomy p q with lt|eq|gt
    · have := mul_le_mul_of_nonneg_left (show p+1 ≤ q by omega) pos.le
      nlinarith
    · exact eq
    · have := mul_le_mul_of_nonneg_left (show q+1 ≤ p by omega) pos.le
      nlinarith
  subst q
  exact ⟨by omega,rfl⟩

theorem unique_lag {x y z a b c w h : ℤ} (pw : 0 < w) (ph : 0 < h)
    (rx : -w < x ∧ x < w) (ra : -w < a ∧ a < w)
    (ry : -h < y ∧ y < h) (rb : -h < b ∧ b < h)
    (eq : x+(2*w-1)*(y+(2*h-1)*z) = a+(2*w-1)*(b+(2*h-1)*c)) :
    x = a ∧ y = b ∧ z = c := by
  obtain ⟨xa,yz⟩ := split_digit (by omega) (by omega) (by omega) eq
  exact ⟨xa,split_digit (by omega) (by omega) (by omega) yz⟩

#print axioms wire_factor
#print axioms gap_factor
#print axioms stretched
#print axioms unique_lag
end Diffraction.Optics
