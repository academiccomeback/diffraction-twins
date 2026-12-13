import Mathlib.Tactic.Ring

/-! Integer certificates for the minimum planar pair and its positive
successor. Row degree zero is at the top. The leftmost cell has x degree zero. -/
set_option autoImplicit false
namespace Diffraction.Examples
variable {R : Type*} [CommRing R]

def common (x y : R) := (1+y+y^2+y^3+y^4)+x*(1+y+y^2+y^3)
def alternating (x y : R) := (1+x^4)*(1-y+y^2-y^3+y^4)
def positive (x y : R) := (1+y^5)*(1+y+x^2+x^2*y^2)

theorem minimum_A (x y : R) :
    (1+x^1+x^2+x^3+x^4+x^5) +
    (x^2+x^3)*y^1 +
    (1+x^1+x^2+x^3+x^4+x^5)*y^2 +
    (x^2+x^3)*y^3 +
    (1+x^2+x^4)*y^4 +
    (x^1+x^5)*y^5 +
    (1+x^4)*y^6 +
    (x^1+x^5)*y^7 +
    (1+x^4)*y^8 =
    common x y * (alternating x y + x^2) := by
  unfold common alternating
  ring

#print axioms minimum_A

theorem minimum_B (x y : R) :
    (1+x^1+x^4+x^5) +
    (1+x^1+x^4+x^5)*y^2 +
    (1+x^2+x^3+x^4)*y^4 +
    (x^1+x^2+x^3+x^5)*y^5 +
    (1+x^2+x^3+x^4)*y^6 +
    (x^1+x^2+x^3+x^5)*y^7 +
    (1+x^2+x^4)*y^8 =
    common x y * (alternating x y + x^2*y^4) := by
  unfold common alternating
  ring

#print axioms minimum_B

theorem positive_A (x y : R) :
    (1+x^2) +
    (1+x^1+x^3)*y^1 +
    (x^1+x^2)*y^2 +
    (x^2+x^3+x^4)*y^3 +
    (x^2)*y^4 +
    (1+x^2+x^4)*y^5 +
    (1+x^1+x^3)*y^6 +
    (x^1+x^2)*y^7 +
    (x^2+x^3+x^4)*y^8 +
    (x^2)*y^9 +
    (x^4)*y^10 =
    positive x y * (1+x*y+x^2*y^3) := by
  unfold positive
  ring

#print axioms positive_A

theorem positive_B (x y : R) :
    (1+x^2) +
    (1)*y^1 +
    (x^1+x^2+x^3)*y^2 +
    (x^1+x^2+x^4)*y^3 +
    (x^2+x^3)*y^4 +
    (1+x^2+x^4)*y^5 +
    (1)*y^6 +
    (x^1+x^2+x^3)*y^7 +
    (x^1+x^2+x^4)*y^8 +
    (x^2+x^3)*y^9 +
    (x^4)*y^10 =
    positive x y * (1+x*y^2+x^2*y^3) := by
  unfold positive
  ring

#print axioms positive_B
end Diffraction.Examples
