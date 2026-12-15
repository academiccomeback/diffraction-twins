import Diffraction.Enumeration.Packed
import Diffraction.Enumeration.ProductsProof
import Diffraction.Atlas.Cost

/-! A lane in a packed mask is a row-major ordinary bitboard. All shifts
and boundary masks commute with taking a lane. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Matrix.Packed
open Manifest Routing Grid

def Lane (w r packed scalar : ℕ) : Prop :=
  ∀ i, packed.testBit (r + w*i) = scalar.testBit i

variable {w r a b x y i j : ℕ} {s : Shape} {A : Routing.Mask Axis} {img : Image}

theorem Lane.band (h : Lane w r a x) (k : Lane w r b y) : Lane w r (a &&& b) (x &&& y) :=
  fun i => by rw [Nat.testBit_and,Nat.testBit_and,h i,k i]

theorem Lane.bor (h : Lane w r a x) (k : Lane w r b y) : Lane w r (a ||| b) (x ||| y) :=
  fun i => by rw [Nat.testBit_or,Nat.testBit_or,h i,k i]

theorem Lane.bxor (h : Lane w r a x) (k : Lane w r b y) : Lane w r (a ^^^ b) (x ^^^ y) :=
  fun i => by rw [Nat.testBit_xor,Nat.testBit_xor,h i,k i]

theorem Lane.shr (h : Lane w r a x) (k : ℕ) : Lane w r (a >>> (w*k)) (x >>> k) := by
  intro i
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight,← h (k+i),Nat.mul_add,add_left_comm]

theorem Lane.shl (h : Lane w r a x) (hr : r < w) (k : ℕ) :
    Lane w r (a <<< (w*k)) (x <<< k) := by
  intro i
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases e : k ≤ i
  · have le := Nat.mul_le_mul_left w e
    have ok : w*k ≤ r+w*i := by omega
    simp only [ge_iff_le,ok,e,decide_true,Bool.true_and]
    rw [Nat.add_sub_assoc le,← Nat.mul_sub,h]
  · have lt := Nat.mul_le_mul_left w (Nat.lt_of_not_ge e)
    rw [Nat.mul_succ] at lt
    have no : ¬w*k ≤ r+w*i := by omega
    simp [e,no]

theorem push_low (hr : r < w) (x y : ℕ) : (push w x y).testBit r = x.testBit r := by
  simp [push,hr,not_le.mpr hr]

theorem push_next (_hr : r < w) (x y i : ℕ) :
    (push w x y).testBit (r+w*(i+1)) = y.testBit (r+w*i) := by
  rw [Nat.mul_succ,← Nat.add_assoc]
  simp [push]

theorem pack_bit (hr : r < w) (img : Image) (i : ℕ) :
    (pack w img).testBit (r+w*i) = (readOr img i 0).testBit r := by
  induction img generalizing i with
  | nil => simp [pack,readOr]
  | cons t img ih =>
    cases i with
    | zero => rw [pack,Nat.mul_zero,Nat.add_zero,push_low hr]; rfl
    | succ i =>
      rw [pack,push_next hr,ih]
      simp [readOr]

theorem lane_pack (hr : r < w) (g : Shows s r img A) (ha : A ⊆ box (dims s))
    (len : img.length = s.volume) (full : img.all Option.isSome = true) :
    Lane w r (pack w img) (encode s A) := by
  intro i
  rw [pack_bit hr]
  by_cases hi : i < s.volume
  · have lt : i < img.length := len ▸ hi
    have known := List.all_eq_true.mp full img[i] (List.getElem_mem _)
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp known
    have at_i : peek img i = some z := by simp [List.getElem?_eq_getElem lt,hz]
    apply Bool.eq_iff_iff.mpr
    rw [bit_encode ha,readOr,at_i]
    exact g hi at_i
  · have lt := lt_of_lt_of_le (encode_lt ha)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hi))
    rw [Nat.testBit_lt_two_pow lt]
    simp [readOr,List.getElem?_eq_none (by omega : img.length ≤ i)]

theorem lane_tile (hr : r < w) (h : a < 2^i) : Lane w r (tile w i a) a := by
  induction i generalizing a with
  | zero =>
    have eq : a = 0 := by simp at h; exact h
    intro j
    simp [eq,tile]
  | succ i ih =>
    intro j
    rw [tile]
    cases j with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero,push_low hr]
      have e : (a &&& 1 == 1) = true ↔ a.testBit 0 = true := by
        simp only [Nat.and_one_is_mod,beq_iff_eq,Nat.mod_two_eq_one_iff_testBit_zero]
      split
      · next eq => simp [e.mp eq,hr]
      · next eq => simp [Bool.eq_false_iff.mpr (mt e.mpr eq)]
    | succ j =>
      have lt : a >>> 1 < 2^i := by
        rw [Nat.shiftRight_eq_div_pow,pow_one,Nat.div_lt_iff_lt_mul (by decide)]
        rwa [pow_succ] at h
      rw [push_next hr,ih lt j,Nat.testBit_shiftRight,Nat.add_comm 1]

theorem lane_board (hr : r < w) (s : Shape) :
    Lane w r (tile w s.volume (Atlas.board s)) (Atlas.board s) := by
  apply lane_tile hr
  rw [Atlas.board,Atlas.bit_eq]
  exact Nat.sub_lt (by positivity) Nat.one_pos

theorem Lane.advance (h : Lane w r a x) (hr : r < w) (k : ℕ) {p q u v : ℕ}
    (hp : Lane w r p u) (hq : Lane w r q v) :
    Lane w r (Atlas.advance (w*k) p q a) (Atlas.advance k u v x) :=
  ((h.shl hr k).band hp).bor ((h.shr k).band hq)

theorem Lane.spread (h : Lane w r a x) (hr : r < w) (s : Shape) :
    Lane w r (Packed.spread w s a) (Atlas.grow s .face x) := by
  have board := lane_board hr s
  have row := h.advance hr 1
    (board.bxor (lane_tile hr (show Atlas.loX s < 2^s.volume from Atlas.marks_small)))
    (board.bxor (lane_tile hr (show Atlas.hiX s < 2^s.volume from Atlas.marks_small)))
  rw [Nat.mul_one] at row
  exact ((h.bor row).bor (h.advance hr s.width
    (board.bxor (lane_tile hr Atlas.marks_small))
    (board.bxor (lane_tile hr Atlas.marks_small)))).bor
    (h.advance hr (s.width*s.height) board board)

end Diffraction.Enumeration.Matrix.Packed
