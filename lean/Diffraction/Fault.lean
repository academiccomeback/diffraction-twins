import Diffraction.Concrete
import Diffraction.Algebra
import Mathlib.Tactic.Ring

/-! Exact spectra after any single cell toggle. For the planar pair use
Z[z]/(z^2-z+1), with z=exp(i*pi/3). For the all-axis example and scalable
family use Gaussian integers. All quantities here are normalized powers. -/
set_option autoImplicit false
namespace Diffraction.Fault

def sixth (i : Nat) : Int × Int :=
  match i % 6 with
  | 0 => (1,0) | 1 => (0,1) | 2 => (-1,1)
  | 3 => (-1,0) | 4 => (0,-1) | _ => (1,-1)

def quarter (i : Nat) : Int × Int :=
  match i % 4 with
  | 0 => (1,0) | 1 => (0,1) | 2 => (-1,0) | _ => (0,-1)

def wave (f : Nat → Int × Int) (m : Nat) : Nat → Int × Int
  | 0 => (0,0)
  | i+1 =>
    let u := wave f m i
    let v := f i
    if (m >>> i) &&& 1 == 1 then (u.1 + v.1, u.2 + v.2) else u

def planePower (m : Nat) :=
  let u := wave (fun i => sixth (i / 6)) m plane.vol
  u.1^2 + u.1*u.2 + u.2^2

def forcedPower (m : Nat) :=
  let u := wave (fun i => quarter (i%7 + 3*(i/7%5))) m forced.vol
  u.1^2 + u.2^2

def within (n : Nat) (test : Nat → Int) (m : Nat) (codes : List Int) :=
  allBelow (fun i => codes.contains (test (m ^^^ (1 <<< i)))) n

theorem sixth_readings :
    planePower pa = 49 ∧ planePower pb = 49 ∧
    within plane.vol planePower pa [36,43,57,64] = true ∧
    within plane.vol planePower pb [37,39,48,52,61,63] = true := by decide +kernel

theorem quarter_readings :
    forcedPower fa = 50 ∧ forcedPower fb = 50 ∧
    within forced.vol forcedPower fa [37,49,53,65] = true ∧
    within forced.vol forcedPower fb [41,61] = true := by decide +kernel

-- At a quarter turn, multiply both complex amplitudes by a unit and/or
-- conjugate them to put the r-odd case into the canonical orientation.
def codes (a b x : ℤ) : Prop := x = 2*a ∨ x = -2*a ∨ x = 2*b ∨ x = -2*b

theorem quarter_step {a b u v : ℤ} (h : u^2 + v^2 = 1)
    (unit : (u = 0 ∧ (v = 1 ∨ v = -1)) ∨ (v = 0 ∧ (u = 1 ∨ u = -1))) :
    codes a b ((a+u)^2+(b+v)^2-(a^2+b^2)-1) := by
  have change : (a+u)^2+(b+v)^2-(a^2+b^2)-1 = 2*a*u+2*b*v := by
    linear_combination h
  rw [change]
  unfold codes
  rcases unit with ⟨rfl,hv|hv⟩|⟨rfl,hu|hu⟩ <;> simp_all

theorem clean_equal (s : ℤ) : s^2+(7*s+5)^2 = (5*s+3)^2+(5*s+4)^2 := by ring

/-- x,y are changes in intensity after subtracting the common baseline
and the unit self-term. The nearest two classes are separated by 4s+2. -/
theorem separation {s x y : ℤ} (pos : 1 ≤ s)
    (a : codes s (7*s+5) x) (b : codes (5*s+3) (5*s+4) y) :
    0 < 4*s+2 ∧ (4*s+2 ≤ x-y ∨ 4*s+2 ≤ y-x) := by
  unfold codes at a b
  omega

/-- Align two arbitrary, equally signed point changes at the origin.
If the two clean powers are equal and the two changed powers are equal,
the centered masks coincide up to inversion. -/
theorem single_change {R : Type*} [CommRing R] [IsDomain R]
    {a ar b br u ur v vr t : R}
    (hu : u*ur=1) (hv : v*vr=1) (ht : t ≠ 0)
    (h : a*ar=b*br) (new : (a+t*u)*(ar+t*ur)=(b+t*v)*(br+t*vr)) :
    a*ur=b*vr ∨ a*ur=br*v := by
  apply reference_rigidity ht
  · calc
      a*ur*(ar*u) = a*ar*(u*ur) := by ring
      _ = b*br*(v*vr) := by rw [hu,hv,h]
      _ = b*vr*(br*v) := by ring
  · have ident (p q i j : R) (hi : i*j=1) :
        (p*j+t)*(q*i+t)=(p+t*i)*(q+t*j) := by
      calc
        _ = (p*j+t*(i*j))*(q*i+t*(i*j)) := by rw [hi]; ring
        _ = (p+t*i)*(q+t*j)*(i*j) := by ring
        _ = _ := by rw [hi]; ring
    rw [ident a ar u ur hu,ident b br v vr hv,new]

#print axioms sixth_readings
#print axioms quarter_readings
#print axioms quarter_step
#print axioms clean_equal
#print axioms separation
#print axioms single_change
end Diffraction.Fault
