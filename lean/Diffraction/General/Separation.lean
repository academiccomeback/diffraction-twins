import Diffraction.General.Response
import Diffraction.Coding

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Pointwise


/-! The linear term survives even after the entire quadratic remainder
has been subtracted. No assumption on independent edits is needed. -/

variable {k n : ℕ}

def linearPart (s : Word n) (F : XY) := liftY (vertR s) * F + liftY (vert s) * turn F

theorem mix_expansion (d s : Word n) (b c : Bool) (E G : Changes) :
    corr (editedMask (mask b d s) E) - corr (editedMask (mask c d s) G) =
    linearPart s (mixed d b c (mask b d s) (mask c d s) E G) +
    (corr (delta (mask b d s) E) - corr (delta (mask c d s) G)) := by
  have hr : turn (liftY (vert s)) = liftY (vertR s) := by simp [vert_reversal]
  unfold editedMask mixed
  generalize delta (mask b d s) E = X
  generalize delta (mask c d s) G = Z
  simp only [linearPart,corr,map_add,map_sub,map_mul,turn_turn]
  simp only [mask,map_mul,hr]
  exact Coding.cross_expansion (liftY (vert s)) (liftY (vertR s)) (strip b d) (turn (strip b d))
    (strip c d) (turn (strip c d)) X (turn X) Z (turn Z) (corr_strip d b c)

theorem many_heavy {L : XY} (S : Finset ℤ) (many : k < S.card)
    (heavy : ∀ i ∈ S, 4*k < weight (L.coeff i)) : 4*k^2 < mass L := by
  have incl : S ⊆ Columns L := by
    intro i hi
    apply Finsupp.mem_support_iff.mpr
    intro z
    have h := heavy i hi
    rw [z,weight_zero] at h
    omega
  calc
    4*k^2 = k*(4*k) := by ring
    _ ≤ S.card*(4*k) := Nat.mul_le_mul_right _ many.le
    _ = ∑ _i ∈ S, 4*k := by simp
    _ < ∑ i ∈ S, weight (L.coeff i) :=
      sum_lt_sum_of_nonempty (card_pos.mp (Nat.zero_lt_of_lt many)) heavy
    _ ≤ mass L := sum_le_sum_of_subset incl

theorem large_linear (hn : 2 ≤ n) (d s : Word n) (hd : HGood k d) (hs : VGood k s)
    (b c : Bool) (p : Bool → XY) {E G : Changes}
    (he : E ∈ possible (12*n) (9*n) k) (hg : G ∈ possible (12*n) (9*n) k)
    (sep : distinguish b c E G) :
    4*k^2 < mass (linearPart s (mixed d b c (p b) (p c) E G)) :=
  many_heavy _ (mixed_columns d hd b c p he hg sep) (mixed_vertical hn d s hs b c _ _ he hg)

theorem small_quadratic (p : XY) (E : Changes) :
    mass (corr (delta p E)) ≤ E.card^2 := by
  rw [corr,delta,map_sum,Finset.sum_mul]
  refine (mass_sum _ _).trans ?_
  rw [sq,← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i _ => ?_
  rw [Finset.mul_sum]
  refine (mass_sum _ _).trans ?_
  simp [dot,Int.natAbs_mul,editSign_abs]

theorem grid_energy (hn : 2 ≤ n) (d s : Word n) (hd : HGood k d) (hs : VGood k s)
    (b c : Bool) {E G : Changes}
    (he : E ∈ possible (12*n) (9*n) k) (hg : G ∈ possible (12*n) (9*n) k)
    (sep : distinguish b c E G) :
    2*(k:ℤ)^2 < energy (corr (editedMask (mask b d s) E) - corr (editedMask (mask c d s) G)) := by
  have hl := large_linear hn d s hd hs b c (fun i => mask i d s) he hg sep
  let L := linearPart s (mixed d b c (mask b d s) (mask c d s) E G)
  let R := corr (delta (mask b d s) E) - corr (delta (mask c d s) G)
  have hr : mass R ≤ k^2 + k^2 := (mass_sub _ _).trans (Nat.add_le_add
    ((small_quadratic _ _).trans (Nat.pow_le_pow_left (possible_iff.mp he).2 _))
    ((small_quadratic _ _).trans (Nat.pow_le_pow_left (possible_iff.mp hg).2 _)))
  have upper : mass L ≤ mass (L+R) + mass R := by
    simpa only [add_sub_cancel_right] using mass_sub (L+R) R
  change 4*k^2 < mass L at hl
  have large : 2*k^2 < mass (L+R) := by omega
  rw [mix_expansion]
  exact lt_of_lt_of_le (by exact_mod_cast large) (mass_le_energy (L+R))

end Diffraction.General
