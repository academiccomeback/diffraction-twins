import Diffraction.General.Seed

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Pointwise


variable {n : ℕ}

def strip (b : Bool) (d : Word n) : XY :=
  seed b * if b then horizR d else horiz d

def mask (b : Bool) (d s : Word n) : XY :=
  liftY (vert s) * strip b d

theorem corr_mul (p q : XY) : corr (p*q) = corr p * corr q := by
  simp only [corr, map_mul]
  ring

theorem corr_turn (p : XY) : corr (turn p) = corr p := by
  rw [corr, turn_turn, mul_comm]; rfl

@[simp] theorem corr_mono (x y : ℤ) : corr (dot x y 1) = 1 := by
  simp [corr, dot_turn, dot_mul]

theorem corr_seed : corr (seed false) = corr (seed true) := by
  rw [seed_product, seed_product, corr_mul, corr_mul, corr_turn, corr_turn]
  have h := Optics.equal_power (x:=Xcell) (y:=Ycell) (a:=turn Xcell) (b:=turn Ycell)
    (corr_mono 1 0) (corr_mono 0 1) 1 1
  simp only [Bool.false_eq_true, ↓reduceIte, corr_mono, one_mul]
  simpa [corr, Optics.wire, Optics.gap] using h

def spanX (n : ℕ) := 12*((n:ℤ)-1)

theorem horiz_reversal (d : Word n) :
    horizR d = single (spanX n) 1 * turn (horiz d) := by
  rw [horiz,horizR,map_sum,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e : spanX n + -(12*(i.val : ℤ)) = 12*(i.rev.val : ℤ) := by
    unfold spanX
    simp only [Fin.val_rev]
    omega
  cases h : d i <;> simp [turn_single, single_mul_single, mul_add, e]

theorem vert_reversal (s : Word n) : vertR s = revY (vert s) := by
  simp only [vert,vertR,map_sum]
  refine sum_congr rfl fun i _ => ?_
  cases h : s i <;> simp

theorem corr_horiz (d : Word n) : corr (horizR d) = corr (horiz d) := by
  rw [horiz_reversal,corr_mul,corr_turn]
  have h : corr (single (spanX n) 1) = 1 := by
    simpa [dot, AddMonoidAlgebra.one_def] using corr_mono (spanX n) 0
  rw [h,one_mul]

theorem corr_strip (d : Word n) (b c : Bool) :
    corr (strip b d) = corr (strip c d) := by
  cases b <;> cases c <;> simp [strip,corr_mul,corr_seed,corr_horiz]

theorem corr_mask (d s : Word n) :
    corr (mask false d s) = corr (mask true d s) := by
  simp only [mask, corr_mul, corr_strip d false true]

theorem translate_at (x y : ℤ) (p : XY) (i j : ℤ) :
    atXY (dot x y 1*p) i j = atXY p (i-x) (j-y) := by
  simp [dot,atXY,sub_eq_add_neg,add_comm]

def offset (b : Bool) : ℤ := if b then -3 else 3
def switchBit (b : Bool) (d : Word n) (i : Fin n) : Bool :=
  if b then d i.rev else d i
def tile (b : Bool) (d : Word n) (i : Fin n) : XY :=
  dot (12*(i.val:ℤ)) 0 1 * seed b +
  if switchBit b d i then dot (12*(i.val:ℤ)) (offset b) 1 * seed b else 0

theorem strip_as_tiles (b : Bool) (d : Word n) : strip b d = ∑ i, tile b d i := by
  cases b with
  | false =>
    simp only [strip,Bool.false_eq_true,↓reduceIte,horiz,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    cases h : d i <;>
      simp [tile,offset,switchBit,dot,h,single_add,AddMonoidAlgebra.one_def,mul_comm,add_mul]
  | true =>
    simp only [strip,↓reduceIte,horizR,Finset.mul_sum]
    rw [← Equiv.sum_comp (Fin.revPerm (n:=n)) (tile true d)]
    refine sum_congr rfl fun i _ => ?_
    cases h : d i <;>
      simp [tile,offset,switchBit,dot,h,single_add,AddMonoidAlgebra.one_def,mul_comm,add_mul]

theorem tile_at (b : Bool) (d : Word n) (i : Fin n) (x y : ℤ) :
    atXY (tile b d i) x y = atXY (seed b) (x-12*(i.val:ℤ)) y +
      if switchBit b d i then atXY (seed b) (x-12*(i.val:ℤ)) (y-offset b) else 0 := by
  unfold tile
  cases switchBit b d i <;> simp [translate_at]

theorem tile_bounds (b : Bool) (d : Word n) (i : Fin n) {x y : ℤ}
    (h : atXY (tile b d i) x y ≠ 0) :
    12*(i.val:ℤ) ≤ x ∧ x < 12*(i.val:ℤ)+12 ∧ -3 ≤ y ∧ y < 6 := by
  rw [tile_at] at h
  by_cases a : atXY (seed b) (x-12*(i.val:ℤ)) y = 0
  · rw [a,zero_add] at h
    split at h
    · have := seed_box b _ _ h
      unfold offset at this; split at this <;> omega
    · contradiction
  · have := seed_box b _ _ a; omega

theorem strip_at (b : Bool) (d : Word n) (i : Fin n) {x y : ℤ}
    (lo : 12*(i.val:ℤ) ≤ x) (hi : x < 12*(i.val:ℤ)+12) :
    atXY (strip b d) x y = atXY (tile b d i) x y := by
  rw [strip_as_tiles, atXY_sum]
  refine sum_eq_single i ?_ (by simp)
  intro j _ h
  by_contra ne
  have := tile_bounds _ _ _ ne
  apply h; exact Fin.ext (by omega)

end Diffraction.General
