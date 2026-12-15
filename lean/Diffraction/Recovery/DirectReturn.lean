import Diffraction.Recovery.DirectGcd
import Diffraction.Returns.Projection

/-!
# The four-edit return by hand

These identities use the same site numbering and toggle operation as
the exhaustive test. Both changes are obtained by moving the central
column of the sign-changing factor by one step towards its middle.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Direct
open General Returns Finset

def firstEdits : Pattern := {2,3,27,32}
def secondEdits : Pattern := {20,21,45,50}

def delta : XY := -(Xcell^2 * (1-Ycell))
def deltaR : XY := Xcell^2 * Ycell^3 * (1-Ycell)

theorem initial_image (b : Bool) : sheet (initial b) = image 6 9 (if b then pb else pa) := by
  rw [sheet,initial,image,marks,← List.toFinset_range,List.map_map]
  rw [← List.toFinset_filter,List.sum_toFinset _ (List.nodup_range.filter _)]
  rfl

theorem base_poly :
    U = 1+Ycell+Ycell^2+Ycell^3+Ycell^4 +
      Xcell*(1+Ycell+Ycell^2+Ycell^3) := by
  have hu : U = liftY J₅ + Xcell * liftY J₄ := by
    rw [U,liftY_apply,liftY_apply,show Xcell = AddMonoidAlgebra.single 1 (1:Y) from rfl,
      AddMonoidAlgebra.single_mul_single,one_mul,add_zero]
  have hy : liftY Y₁ = Ycell := rfl
  rw [hu]
  simp only [J₅,J₄,map_add,map_one,map_pow,hy]

theorem telescope : (1-Ycell)*U = 1+Xcell-Ycell^5-Xcell*Ycell^4 := by
  rw [base_poly]
  ring

theorem move_first :
    U*delta = dot 3 4 1 + dot 2 5 1 - (dot 2 0 1 + dot 3 0 1) := by
  rw [delta,show U * -(Xcell^2*(1-Ycell)) = -Xcell^2*((1-Ycell)*U) by ring,telescope]
  rw [show -Xcell^2*(1+Xcell-Ycell^5-Xcell*Ycell^4) =
      Xcell^3*Ycell^4 + Xcell^2*Ycell^5 - (Xcell^2+Xcell^3) by ring]
  norm_num [Xcell,Ycell,pow_succ,dot_mul]

theorem move_second :
    U*deltaR = dot 2 3 1 + dot 3 3 1 - (dot 3 7 1 + dot 2 8 1) := by
  rw [deltaR,show U*(Xcell^2*Ycell^3*(1-Ycell)) =
    Xcell^2*Ycell^3*((1-Ycell)*U) by ring,telescope]
  rw [show Xcell^2*Ycell^3*(1+Xcell-Ycell^5-Xcell*Ycell^4) =
      Xcell^2*Ycell^3 + Xcell^3*Ycell^3 - (Xcell^3*Ycell^7+Xcell^2*Ycell^8) by ring]
  norm_num [Xcell,Ycell,pow_succ,dot_mul]

private theorem band (i : ℤ) :
    (AddMonoidAlgebra.single i alt : XY) =
      dot i 0 1-dot i 1 1+dot i 2 1-dot i 3 1+dot i 4 1 := by
  simp only [alt,Y₁,AddMonoidAlgebra.single_add,AddMonoidAlgebra.single_sub,
    AddMonoidAlgebra.single_pow,one_pow,show (1:Y) = AddMonoidAlgebra.single 0 1 from rfl]
  norm_num [dot]

theorem reflected_residual : Vr = dot 4 4 1 * turn V := by
  have h : (AddMonoidAlgebra.single 2 (Y₁^4) : XY) = dot 2 4 1 := by
    norm_num [Y₁,dot]
  rw [V,Vr,h,show (AddMonoidAlgebra.single 2 (1:Y) : XY) = dot 2 0 1 from rfl,
    H,band,band]
  norm_num [dot_turn,mul_add,mul_sub,dot_mul]
  abel

theorem reflected_delta : deltaR = dot 4 4 1 * turn delta := by
  rw [show delta = dot 2 1 1-dot 2 0 1 by
        rw [delta,show -(Xcell^2*(1-Ycell)) = Xcell^2*Ycell-Xcell^2 by ring]
        norm_num [Xcell,Ycell,pow_succ,dot_mul],
      show deltaR = dot 2 3 1-dot 2 4 1 by
        rw [deltaR,mul_sub]
        norm_num [Xcell,Ycell,pow_succ,dot_mul]]
  norm_num [dot_turn,mul_sub,dot_mul]

theorem flip_corr (p : XY) :
    corr (U*p) = corr (U*(dot 4 4 1 * turn p)) := by
  have h : dot 4 4 1 * turn (dot 4 4 1) = 1 := by norm_num [dot_turn,dot_mul]
  simp only [corr,map_mul,turn_turn]
  calc
    _ = (U*p*(turn U*turn p))*(dot 4 4 1*turn (dot 4 4 1)) := by rw [h,mul_one]
    _ = _ := by ring

theorem clean_power (u v : ℝ) : intensity (image 6 9 pa) u v = intensity (image 6 9 pb) u v := by
  rw [plane_a,plane_b,A,B,reflected_residual]
  exact intensity_eq_of_corr (flip_corr V) u v

theorem legal_moves :
    firstEdits.card = 4 ∧ secondEdits.card = 4 ∧
    firstEdits ⊆ range 54 ∧ secondEdits ⊆ range 54 ∧
    initial false \ paint false firstEdits = {2,3} ∧
    paint false firstEdits \ initial false = {27,32} ∧
    initial true \ paint true secondEdits = {45,50} ∧
    paint true secondEdits \ initial true = {20,21} := by
  decide +kernel

theorem sheet_move (P Q : Pattern) : sheet Q = sheet P + (sheet (Q \ P)-sheet (P \ Q)) := by
  have hp : sheet (P \ Q) + sheet (P ∩ Q) = sheet P := by
    unfold sheet
    rw [← sum_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
  have hq : sheet (Q \ P) + sheet (P ∩ Q) = sheet Q := by
    rw [inter_comm]
    unfold sheet
    rw [← sum_union (disjoint_sdiff_inter _ _),sdiff_union_inter]
  rw [← hp,← hq]
  abel

theorem first_change : sheet (paint false firstEdits) = U*(V+delta) := by
  obtain ⟨_,_,_,_,h₀,h₁,_,_⟩ := legal_moves
  rw [sheet_move (initial false),h₀,h₁,initial_image,if_neg (by decide : ¬ false=true),
    plane_a,A,mul_add,move_first]
  norm_num [sheet]

theorem second_change : sheet (paint true secondEdits) = U*(Vr+deltaR) := by
  obtain ⟨_,_,_,_,_,_,h₀,h₁⟩ := legal_moves
  rw [sheet_move (initial true),h₀,h₁,initial_image,if_pos rfl,plane_b,B,mul_add,move_second]
  norm_num [sheet]

theorem four_edit_return (u v : ℝ) :
    intensity (sheet (paint false firstEdits)) u v =
      intensity (sheet (paint true secondEdits)) u v := by
  rw [first_change,second_change,reflected_residual,reflected_delta,← mul_add,← map_add]
  exact intensity_eq_of_corr (flip_corr _) u v

end Diffraction.Direct

