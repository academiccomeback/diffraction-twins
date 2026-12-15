import Diffraction.Atlas.Numbers

set_option autoImplicit false
namespace Diffraction.Optics
open Atlas
open Enumeration.Manifest


/-! Finite binary layers, x first, followed by y. The reverse of a
layer reflects both in-plane coordinates. -/

def area (s : Shape) := s.width * s.height

def low (n a : ℕ) := a % bit n
def high (n a : ℕ) := a >>> n
def join (n a c : ℕ) := a + (c <<< n)
def rev (n a : ℕ) := marks n fun i => a.testBit (n-1-i)
def spread (n a : ℕ) := total (fun i => if a.testBit i then bit (2*i) else 0) n
def wt (n a b : ℕ) := mass n (a ^^^ b)

end Diffraction.Optics
