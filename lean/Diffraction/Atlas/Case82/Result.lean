import Diffraction.Atlas.Case82.ProfileList
import Diffraction.Atlas.Case82.Search
import Diffraction.Atlas.ReturnProblem
import Diffraction.Atlas.Examples

/-!
# From completed case 82 checks to the public optical return list

The entry and its bit positions are linked directly to the shared atlas.
The witnesses P and Q can be any subsets of the box. In particular this
step imposes no constraints on their new contacts or crossing states.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas.Case82
open Finset Routing
open Enumeration.Manifest Enumeration.Grid

theorem clean_A : boardOf (get 82).a = A := by decide +kernel
theorem clean_B : boardOf (get 82).b = B := by decide +kernel

theorem on_masks (db : Cache) (checks : ∀ t ∈ tasks,search db t)
    {m n : ℕ} (hm : m < 2^72) (hn : n < 2^72)
    (h : Homometric (pixels shape m) (pixels shape n))
    (ha : mass 72 ((get 82).a ^^^ m) ≤ 6) (hb : mass 72 ((get 82).b ^^^ n) ≤ 6) :
    (m = (get 82).a ∧ n = (get 82).b) ∨ (m,n) ∈ hits 82 := by
  rw [← dist_board,clean_A] at ha
  rw [← dist_board,clean_B] at hb
  have test := checks _ (task_complete ha hb (profiles_equal h))
  have sound := search_ok (board_small m) (board_small n) ha hb (signatures_equal h) test
  rw [encode_board hm,encode_board hn] at sound
  refine sound.imp_left fun e => ?_
  have a := congrArg Six.encode (e.1.trans clean_A.symm)
  have b := congrArg Six.encode (e.2.trans clean_B.symm)
  rw [encode_board hm,encode_board (show (get 82).a < 2^72 by decide +kernel)] at a
  rw [encode_board hn,encode_board (show (get 82).b < 2^72 by decide +kernel)] at b
  exact ⟨a,b⟩

theorem of_success (db : Cache) (checks : ∀ t ∈ tasks,search db t)
    {x : Entry} (hx : x ∈ entries) (i : x.id = 82) {P Q : Routing.Mask Axis}
    (o : Optical x 6 P Q) : (encode x.s P,encode x.s Q) ∈ hits 82 := by
  have eq := of_id hx i (by decide) (by decide)
  subst x
  have hp : P ⊆ box (dims shape) := o.insideP
  have hq : Q ⊆ box (dims shape) := o.insideQ
  have a := o.first
  have b := o.second
  change distance (pixels shape (get 82).a) P ≤ 6 at a
  change distance (pixels shape (get 82).b) Q ≤ 6 at b
  have ha := (distance_eq shape (get 82).a (encode shape P)).symm.le
  have hb := (distance_eq shape (get 82).b (encode shape Q)).symm.le
  rw [pixels_encode hp] at ha
  rw [pixels_encode hq] at hb
  have e : Homometric (pixels shape (encode shape P)) (pixels shape (encode shape Q)) := by
    rw [pixels_encode hp,pixels_encode hq]
    exact o.same
  have result := on_masks db checks (encode_lt hp) (encode_lt hq) e (ha.trans a) (hb.trans b)
  refine result.resolve_left ?_
  rintro ⟨ea,eb⟩
  have ca := pixels_encode hp
  have cb := pixels_encode hq
  rw [ea] at ca
  rw [eb] at cb
  exact o.changed.elim (fun h => h ca.symm) (fun h => h cb.symm)

end Diffraction.Atlas.Case82

