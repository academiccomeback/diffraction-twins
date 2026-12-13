import Diffraction.Concrete

/-! Four changes that restore the optical ambiguity and two changes that
attain the squared RMS separation eight. Only the upper witness, not the
exhaustive lower bound, is checked here. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
namespace Diffraction.Return
def da : Nat := (1 <<< 2) + (1 <<< 3) + (1 <<< 27) + (1 <<< 32)
def db : Nat := (1 <<< 20) + (1 <<< 21) + (1 <<< 45) + (1 <<< 50)
def ea := pa ^^^ da
def eb := pb ^^^ db

theorem four_changes :
    countBits 54 da = 4 ∧ countBits 54 db = 4 ∧
    (da ||| db) &&& (plane.left ||| plane.right) = 0 ∧
    plane.cross ea = true ∧ plane.cross eb = false ∧
    plane.same ea eb = true ∧ plane.same ea pa = false := by decide +kernel

def diffAt (p q i : Nat) :=
  let u := countBits 54 (p &&& (p >>> i))
  let v := countBits 54 (q &&& (q >>> i))
  ((u-v)+(v-u))^2

def total (p q : Nat) : Nat → Nat
  | 0 => diffAt p q 0
  | n+1 => 2*diffAt p q (n+1) + total p q n

def near : Nat := 1 + (1 <<< 47)
theorem attained :
    countBits 54 near = 2 ∧
    total (plane.padded (pa ^^^ near) 54) (plane.padded (pb ^^^ near) 54)
      (plane.index 53) = 8 := by decide +kernel

end Diffraction.Return
