import Diffraction.Recovery.DirectSum
import Diffraction.Atlas.Data

/-!
# Exclusion in all four simultaneous orientations

Any translated reflection carries an aligned layout to an aligned
layout, with the offset absorbed into its two placement origins. The
short finite check below compares lists of coordinates, with no reliance
on the representative chosen by the enumeration.
-/

set_option autoImplicit false
namespace Diffraction.Direct
open General

theorem image_permutation {w h m : ℕ} {L : List Site} (hn : L.Nodup)
    (he : image w h m = poly L) : L.Perm (marks w h m) := by
  have hm : (marks w h m).Nodup :=
    List.Nodup.map (pos_injective w) (List.nodup_range.filter _)
  apply (List.perm_ext_iff_of_nodup hn hm).mpr
  rintro ⟨x,y⟩
  have hh := congrArg (fun p => atXY p x y) he
  simp only [image_at,poly,at_of_list L hn] at hh
  by_cases hl : (x,y) ∈ L <;> by_cases hr : (x,y) ∈ marks w h m <;>
    simp [hl,hr] at hh ⊢

def reflected (a b : Bool) : Site →+ Site where
  toFun p := (if a then -p.1 else p.1, if b then -p.2 else p.2)
  map_zero' := by cases a <;> cases b <;> simp
  map_add' x y := by cases a <;> cases b <;> simp [Prod.ext_iff,add_comm]

theorem reflected_injective (a b : Bool) : Function.Injective (reflected a b) := by
  intro x y h
  cases a <;> cases b <;> simpa [reflected,Prod.mk.injEq,Prod.ext_iff] using h

def reposition (f : Site →+ Site) (c : Site) (p : Site) := c + f p

theorem transform_layout (f : Site →+ Site) (c : Site) (S T : List Site)
    (a : Site) (r : Bool) :
    layout (S.map f) (T.map f) (reposition f c a) r =
      (layout S T a r).map (reposition f c) := by
  induction S with
  | nil => simp [layout]
  | cons s S ih =>
    simp only [layout,List.map_cons,List.flatMap_cons,List.map_append,List.map_map,
      Function.comp_def] at ih ⊢
    rw [ih]
    cases r <;> simp [reposition,add_assoc]

theorem reorient {w h a b x y : ℕ} {f : Site →+ Site} (hf : Function.Injective f)
    (c : Site)
    (hx : ((marks w h a).map (reposition f c)).Perm (marks w h x))
    (hy : ((marks w h b).map (reposition f c)).Perm (marks w h y))
    (hal : Aligned (image w h a) (image w h b)) :
    Aligned (image w h x) (image w h y) := by
  obtain ⟨S,T,p,q,hs,ht,hl,hr,hp,hq⟩ := hal
  have hg : Function.Injective (reposition f c) :=
    fun _ _ h => hf (add_left_cancel h)
  refine ⟨S.map f,T.map f,reposition f c p,reposition f c q,hs.map hf,ht.map hf,?_,?_,?_,?_⟩
  · rw [transform_layout]
    exact hl.map hg
  · rw [transform_layout]
    exact hr.map hg
  · rw [transform_layout,image_poly]
    exact (poly_eq (((image_permutation hl hp).map _).trans hx)).symm
  rw [transform_layout,image_poly]
  exact (poly_eq (((image_permutation hr hq).map _).trans hy)).symm

def shift54 (a b : Bool) : Site := (if a then 5 else 0,if b then 8 else 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem orientations :
    (Atlas.atlas ⟨6,9,1⟩).length = 4 ∧
    ∀ z ∈ Atlas.atlas ⟨6,9,1⟩, ∃ a b : Bool,
      ((marks 6 9 z.1).map (reposition (reflected a b) (shift54 a b))).Perm (marks 6 9 pa) ∧
      ((marks 6 9 z.2).map (reposition (reflected a b) (shift54 a b))).Perm (marks 6 9 pb) := by
  decide +kernel

/-- None of the four oriented masks in the area-54 atlas is an aligned
direct sum, even with independent translations of its two outputs. -/
theorem plane_atlas_impossible {a b : ℕ} (h : (a,b) ∈ Atlas.atlas ⟨6,9,1⟩) :
    ¬ Aligned (image 6 9 a) (image 6 9 b) := by
  obtain ⟨x,y,hx,hy⟩ := orientations.2 _ h
  exact fun e => plane_impossible (reorient (reflected_injective x y) (shift54 x y) hx hy e)

end Diffraction.Direct

