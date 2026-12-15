import Diffraction.Atlas.Witness
import Diffraction.Atlas.Receipts

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Each original atlas representative, with the claims from its row of the
public record interpreted as mathematical statements about coordinate sets. -/

def Entry.A (x : Entry) := pixels x.s x.a
def Entry.B (x : Entry) := pixels x.s x.b

structure Verified (x : Entry) : Prop where
  robust : Robust 0 (dims x.s) x.A x.B
  joint : Joint (dims x.s) x.A x.B
  codeA : encode x.s x.A = x.a
  codeB : encode x.s x.B = x.b
  populationA : x.A.card = x.sites
  populationB : x.B.card = x.sites
  different : ((x.A \ x.B) ∪ (x.B \ x.A)).card = x.changes
  occupiedLags : (lags x.A).card = x.lags
  wireEq : wire 0 (dims x.s) x.A = 2
  gapEq : gap 0 Face (dims x.s) x.B = 2
  cut : let E := pixels x.s x.cut
        E ⊆ x.A ∧ E.card = 2 ∧ ¬ Cross 0 Face (dims x.s) (x.A \ E)
  bridge : let E := pixels x.s x.bridge
           E ⊆ box (dims x.s) \ x.B ∧ E.card = 2 ∧ Cross 0 Face (dims x.s) (x.B ∪ E)
  xy : ExactCost x.s .xy x.A x.xy
  xz : ExactCost x.s .xz x.A x.xz
  diagonal : x.corners = true ↔ Cross 0 Corner (dims x.s) x.B
  diagonalSafe : x.cornerSafe = true ↔ 2 ≤ gap 0 Corner (dims x.s) x.B

variable {x : Entry}

theorem change_count (s : Shape) (a b : ℕ) : pixels s (a ^^^ b) =
    (pixels s a \ pixels s b) ∪ (pixels s b \ pixels s a) := by
  ext q
  simp only [in_xor,mem_union,mem_sdiff]
  tauto

theorem evidence_ok (g : graphs x.s = true) (h : x.evidence = true) : Verified x := by
  simp only [Entry.evidence,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p,v⟩,sa⟩,sb⟩,j⟩,m⟩,eq⟩,c⟩,d⟩,l⟩,t⟩,e⟩,no⟩,b⟩,y⟩,z⟩,diag⟩,safe⟩ := h
  have invert (u v : Bool) (a : (u == v) = false) : (!u) = v := by
    cases u <;> cases v <;> first | rfl | contradiction
  have eqSafe := invert _ _ safe
  have cut := cut_valid g e
  have w := path_pair g p t
  have upper := (wire_le cut.1 cut.2.2).trans cut.2.1.le
  have q := gap_two g p no b
  have opt := (power_iff v).mp eq
  rw [mass_ok] at c
  rw [mass_ok,change_count] at d
  rw [active v] at l
  exact ⟨⟨pos_ok p,inside _ _,inside _ _,opt,sameEnds_iff.mp m,w,q.ge⟩,
    joint_ok j,encode_pixels (sa.trans_lt (board_small _)),
    encode_pixels (sb.trans_lt (board_small _)),c,(Enumeration.population opt).symm.trans c,
    d,l,le_antisymm upper w,q,cut,repair_valid g b,exactAt_sound g y,exactAt_sound g z,
    diag ▸ test_iff g,eqSafe ▸ corner_proof g p⟩

theorem graph_of_member (h : x ∈ entries) : graphs x.s = true :=
  List.all_eq_true.mp checked_shapes _ (List.contains_iff_mem.mp (List.all_eq_true.mp shape_check _ h))

/-- All 262 rows are valid, independently of the search that found them. -/
theorem all_verified (h : x ∈ entries) : Verified x :=
  evidence_ok (graph_of_member h) (List.all_eq_true.mp checked_entries x h)

end Diffraction.Atlas
