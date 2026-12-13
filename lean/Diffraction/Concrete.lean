/-!
Finite verification in Lean's kernel. No external library, compilation oracle,
or file input is used. The leftmost site in a row is the low bit. Rows run
along y then z. The electrodes occupy the two x faces, outside the mask.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Diffraction

structure Box where
  w : Nat
  h : Nat
  d : Nat

def Box.vol (b : Box) := b.w * b.h * b.d

def Box.universe (b : Box) := (1 <<< b.vol : Nat) - 1

def Mask (w : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => r + (Mask w rs <<< w)

def Box.left (b : Box) := b.universe / ((1 <<< b.w) - 1)

def Box.right (b : Box) := b.left <<< (b.w - 1)

def Box.top (b : Box) :=
  b.universe / ((1 <<< (b.w * b.h)) - 1) * ((1 <<< b.w) - 1)

def Box.bottom (b : Box) := b.top <<< (b.w * (b.h-1))

-- Values leaving the volume are masked out at the next intersection.
def Box.grow (b : Box) (allowY allowZ : Bool) (p : Nat) : Nat :=
  let ex := ((p &&& (b.universe - b.right)) <<< 1) ||| ((p &&& (b.universe - b.left)) >>> 1)
  let ey := if allowY then
      ((p &&& (b.universe - b.bottom)) <<< b.w) ||| ((p &&& (b.universe - b.top)) >>> b.w)
    else 0
  let ez := if allowZ then (p <<< (b.w * b.h)) ||| (p >>> (b.w * b.h)) else 0
  p ||| ex ||| ey ||| ez

def Box.flood (b : Box) (ay az : Bool) (m : Nat) : Nat → Nat → Nat
  | 0, p => p
  | n+1, p =>
    let q := m &&& b.grow ay az p
    if p == q then p else b.flood ay az m n q

def Box.cross (b : Box) (m : Nat) (ay := true) (az := true) :=
  (b.flood ay az m b.vol (m &&& b.left) &&& b.right) != 0

def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allBelow p n

def Box.robust (b : Box) (m : Nat) (answer : Bool) :=
  (b.cross m == answer) &&
    allBelow (fun i => b.cross (m ^^^ (1 <<< i)) == answer) b.vol

def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, m => if m == 0 then 0 else 1 + countBits fuel (m &&& (m - 1))

-- I(x,y,z) = x + (2w-1)y + (2w-1)(2h-1)z.
-- Each coordinate of a difference lies in the balanced digit range.
def Box.index (b : Box) (i : Nat) :=
  i % b.w + (2*b.w-1)*(i / b.w % b.h + (2*b.h-1)*(i / (b.w*b.h)))

def Box.padded (b : Box) (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => b.padded m n ||| (((m >>> n) &&& 1) <<< b.index n)

def Box.same (b : Box) (a c : Nat) :=
  let p := b.padded a b.vol
  let q := b.padded c b.vol
  allBelow (fun i =>
    countBits b.vol (p &&& (p >>> i)) == countBits b.vol (q &&& (q >>> i)))
    (b.index (b.vol-1) + 1)

def Box.witness (b : Box) (a c size : Nat) :=
  (a <= b.universe) && (c <= b.universe) &&
  (countBits b.vol a == size) && (countBits b.vol c == size) &&
  (((a ^^^ c) &&& (b.left ||| b.right)) == 0) &&
  b.same a c && b.robust a true && b.robust c false

def plane : Box := ⟨6,9,1⟩
def pa := Mask 6 [63,12,63,12,21,34,17,34,17]
def pb := Mask 6 [51,0,51,0,29,46,29,46,21]

theorem planar_witness : plane.witness pa pb 27 = true := by decide +kernel

def slim : Box := ⟨5,11,1⟩
def sa := Mask 5 [5,11,6,28,4,21,11,6,28,4,16]
def sb := Mask 5 [5,1,14,22,12,21,1,14,22,12,16]
theorem slim_witness : slim.witness sa sb 24 = true := by decide +kernel

def stacked : Box := ⟨6,5,2⟩
def ta := Mask 6 [63,12,21,34,17, 63,12,42,17,34]
def tb := Mask 6 [51,0,29,46,21, 51,0,46,29,42]
theorem volume_witness : stacked.witness ta tb 30 = true := by decide +kernel

def spatial : Box := ⟨8,4,2⟩
def va := Mask 8 [5,63,215,102, 1,42,226,60]
def vb := Mask 8 [15,119,183,68, 3,112,174,40]
theorem spatial_witness : spatial.witness va vb 30 = true := by decide +kernel

-- Removing either transverse direction destroys every path in the original.
theorem needs_both_axes :
    spatial.cross va false true = false ∧ spatial.cross va true false = false := by
  decide +kernel

def forced : Box := ⟨7,5,2⟩
def fa := Mask 7 [30,34,46,75,4, 48,115,116,88,32]
def fb := Mask 7 [10,58,6,109,6, 16,113,118,104,48]
theorem forced_witness : forced.witness fa fb 30 = true := by decide +kernel
theorem still_needs_both_axes :
    allBelow (fun i =>
      let m := fa ^^^ (1 <<< i)
      !(forced.cross m true false) && !(forced.cross m false true)) forced.vol = true ∧
    forced.cross fa true false = false ∧ forced.cross fa false true = false := by
  decide +kernel

-- In the strong corner convention expand successively in x, y, z.
-- Intersect with occupied sites after, not between, the three expansions.
def Box.cornerStep (b : Box) (p : Nat) :=
  let q := (b.grow false false p) &&& b.universe
  let r := q ||| ((q &&& (b.universe - b.bottom)) <<< b.w) |||
    ((q &&& (b.universe - b.top)) >>> b.w)
  let s := r &&& b.universe
  s ||| (s <<< (b.w*b.h)) ||| (s >>> (b.w*b.h))

def Box.cornerFlood (b : Box) (m : Nat) : Nat → Nat → Nat
  | 0, p => p
  | n+1, p =>
    let q := m &&& b.cornerStep p
    if p == q then p else b.cornerFlood m n q

def Box.noCorner (b : Box) (m : Nat) :=
  (b.cornerFlood m b.vol (m &&& b.left) &&& b.right) == 0

def corners : Box := ⟨6,6,2⟩
def ca := Mask 6 [1,11,34,34,62,12, 1,11,34,34,62,12]
def cb := Mask 6 [3,19,32,46,46,8, 3,19,32,46,46,8]
theorem corner_witness : corners.witness ca cb 30 = true := by decide +kernel
theorem still_off_with_corners : corners.noCorner cb = true ∧
    allBelow (fun i => corners.noCorner (cb ^^^ (1 <<< i))) corners.vol = true := by
  decide +kernel

def strip : Box := ⟨12,3,1⟩
def ra := Mask 12 [1300,4095,3224]
def rb := Mask 12 [260,3003,4030]
theorem strip_optics : strip.same ra rb = true := by decide +kernel

-- A two-change witness on each side, making the one-defect guarantee sharp.
theorem planar_two :
    plane.cross (pa ^^^ 4097) = false ∧ plane.cross (pb ^^^ 12) = true := by
  decide +kernel

#print axioms planar_witness
#print axioms slim_witness
#print axioms volume_witness
#print axioms spatial_witness
#print axioms needs_both_axes
#print axioms forced_witness
#print axioms still_needs_both_axes
#print axioms corner_witness
#print axioms still_off_with_corners
#print axioms strip_optics
#print axioms planar_two
end Diffraction
