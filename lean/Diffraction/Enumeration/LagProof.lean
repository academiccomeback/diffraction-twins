import Diffraction.Enumeration.Reads

/-! Every selected lag check passes for the true binary pair, even on a
partial assignment. Incomplete windows are skipped, and testing only a
few low bits of a count can at worst leave extra candidates. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Matrix
open Manifest Routing Grid Finset

variable {s c : Shape} {A B : Routing.Mask Axis} {a b : Image}
  {i j r : ℕ} {back : Bool} {u v : Index Axis} {U V : Poly Axis ℤ}

theorem window_pass (ha : Shows s r a A) (hb : Views s r b back B)
    (hi : i < s.volume) (hj : j < s.volume)
    (good : WindowOK s c (locate s i) (locate s j) →
      hits s c (locate s i) (locate s j) A = hits s c (locate s i) (locate s j) B)
    (bits : ℕ) : (window s c a b back i j bits).testBit r = false := by
  unfold window
  dsimp only
  split
  · next ok =>
    have w := window_ok hi hj ok
    split
    · simp
    · next xs ex =>
      split
      · simp
      · next ys ey =>
        apply differ_bit
        rw [w.read ha.direct ex,w.read hb ey,good w]
  · simp

theorem volume_pos (h : Robust 0 (dims s) A B) : 0 < s.volume := by
  have a := h.positive 0
  have b := h.positive 1
  have c := h.positive 2
  simp only [dims,xyz_x,xyz_y,xyz_z] at a b c
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem lag_pass (h : Robust 0 (dims s) A B)
    (f : Factors (cap (dims s)) (code ℤ A) (code ℤ B) u v U V)
    (ha : Shows s r a A) (hb : Shows s r b B) (bits addr : ℕ) :
    (lag s (lengths u) (lengths v) a b bits addr).testBit r = false := by
  have hi := Nat.mod_lt addr (volume_pos h)
  have hj := Nat.mod_lt (addr/s.volume) (volume_pos h)
  unfold lag
  dsimp only
  split
  · exact window_pass ha hb.direct hi hj
      (fun w => w.equal h.insideA h.insideB f (no_clips _)) _
  split
  · exact window_pass ha hb.direct hi hj
      (fun w => w.equal h.insideA h.insideB f (clips_flat _)) _
  · exact window_pass ha hb.invert hi hj
      (fun w => w.rotated h.insideA h.insideB f (clips_flat _)) _

theorem lags_pass (h : Robust 0 (dims s) A B)
    (f : Factors (cap (dims s)) (code ℤ A) (code ℤ B) u v U V)
    (ha : Shows s r a A) (hb : Shows s r b B) (bits : ℕ) (checks : List ℕ) :
    (lags s (lengths u) (lengths v) a b bits checks).testBit r = false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,lags,unionBits_bit]
  rintro ⟨x,hx,yes⟩
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  rw [lag_pass h f ha hb] at yes
  contradiction

end Diffraction.Enumeration.Matrix
