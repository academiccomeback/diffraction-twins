import Diffraction.Recovery.DirectObstruction

/-!
# Direct sums and the two smallest examples

A layout lists one site for each ordered choice of a base point and a
tile point. No repetitions in the layout means every occupied site has
exactly one representation. Each output can be translated independently.
-/

set_option autoImplicit false
namespace Diffraction.Direct
open General

abbrev Site := ℤ × ℤ

def layout (S T : List Site) (a : Site) (reverse : Bool) :=
  S.flatMap fun s => T.map fun t => a+s+(if reverse then -t else t)

noncomputable def poly (S : List Site) : XY := (S.map fun s => dot s.1 s.2 1).sum

/-- A translated copy of S+T paired with a translated copy of S−T.
The two complete lists enumerate every choice exactly once. -/
def Aligned (P Q : XY) :=
  ∃ (S T : List Site) (a b : Site), S.Nodup ∧ T.Nodup ∧
    (layout S T a false).Nodup ∧ (layout S T b true).Nodup ∧
    P = poly (layout S T a false) ∧ Q = poly (layout S T b true)

theorem poly_positive (T : List Site) : Nonnegative (poly T) := by
  intro i j
  induction T with
  | nil => simp [poly]
  | cons t T ih =>
    rw [show poly (t::T) = dot t.1 t.2 1 + poly T by simp [poly],atXY_add]
    exact add_nonneg (by rw [dot_at];split <;> decide) ih

theorem map_factor (a : Site) (T : List Site) (r : Bool) :
    poly (T.map fun t => a + (if r then -t else t)) =
      dot a.1 a.2 1 * (if r then turn (poly T) else poly T) := by
  induction T with
  | nil => simp [poly]
  | cons t T ih =>
    cases r <;> simp only [poly,List.map_cons,List.sum_cons,if_true,Bool.false_eq_true,
      if_false,map_add,dot_turn,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,
      mul_add,dot_mul,one_mul] at ih ⊢ <;> rw [ih]

theorem layout_factor (S T : List Site) (a : Site) (r : Bool) :
    poly (layout S T a r) =
      dot a.1 a.2 1 * (poly S * (if r then turn (poly T) else poly T)) := by
  induction S with
  | nil => simp [poly,layout]
  | cons s S ih =>
    have he : poly (layout (s::S) T a r) =
        poly (T.map fun t => a+s+(if r then -t else t)) + poly (layout S T a r) := by
      simp only [layout,List.flatMap_cons,poly,List.map_append,List.sum_append]
    rw [he,map_factor,ih,show poly (s::S) = dot s.1 s.2 1 + poly S by simp [poly],
      add_mul,mul_add,← mul_assoc (dot a.1 a.2 1) (dot s.1 s.2 1),dot_mul,one_mul]
    rfl

theorem plane_impossible : ¬ Aligned (image 6 9 pa) (image 6 9 pb) := by
  rw [plane_a,plane_b]
  rintro ⟨S,T,a,b,_,_,_,_,ha,hb⟩
  rw [layout_factor,if_neg (by decide : ¬ false = true),← mul_assoc] at ha
  rw [layout_factor,if_pos rfl] at hb
  apply obstruction (x := b.1-a.1) (y := b.2-a.2) (poly_positive T) ha
  rw [hb,mul_assoc (dot a.1 a.2 1),
    ← mul_assoc _ (dot a.1 a.2 1),dot_mul,
    sub_add_cancel,sub_add_cancel,one_mul]

def base55 : List Site :=
  [(0,0),(0,1),(2,0),(2,2),(0,5),(0,6),(2,5),(2,7)]

def tile55 : List Site := [(0,0),(1,1),(2,3)]

theorem slim_layouts :
    (layout base55 tile55 (0,0) false).Perm (marks 5 11 sa) ∧
    (layout base55 tile55 (2,3) true).Perm (marks 5 11 sb) := by
  decide +kernel

theorem slim_unique :
    (layout base55 tile55 (0,0) false).Nodup ∧ (layout base55 tile55 (2,3) true).Nodup ∧
    (layout base55 tile55 (0,0) false).length = 24 ∧
    (layout base55 tile55 (2,3) true).length = 24 := by
  decide +kernel

theorem poly_eq {S T : List Site} (p : S.Perm T) : poly S = poly T :=
  (p.map fun x : Site => dot x.1 x.2 1).sum_eq

theorem image_poly (w h m : ℕ) : image w h m = poly (marks w h m) := rfl

theorem slim_aligned : Aligned (image 5 11 sa) (image 5 11 sb) := by
  refine ⟨base55,tile55,(0,0),(2,3),by decide,by decide,slim_unique.1,slim_unique.2.1,?_,?_⟩
  · rw [image_poly,poly_eq slim_layouts.1]
  rw [image_poly,poly_eq slim_layouts.2]

theorem slim_factors :
    image 5 11 sa = (1+Ycell^5)*(1+Ycell+Xcell^2+Xcell^2*Ycell^2) *
      (1+Xcell*Ycell+Xcell^2*Ycell^3) ∧
    image 5 11 sb = (1+Ycell^5)*(1+Ycell+Xcell^2+Xcell^2*Ycell^2) *
      (1+Xcell*Ycell^2+Xcell^2*Ycell^3) := by
  rw [image,image,sa_marks,sb_marks]
  constructor <;> norm_num [Xcell,Ycell,pow_succ,mul_add,add_mul,dot_mul] <;> abel

end Diffraction.Direct

