import Diffraction.Routing.Figure6
import Diffraction.Routing.Cube

/-! The sharpness assertion following Theorem 7. For the exact masks of
Figure 6, the tiled deletion and corner-addition distances are 2m² and 2m. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Diffraction.Routing
open Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {m : ℕ}

/-- Deleting the patches contributed by all left contacts suffices. -/
theorem contact_cut (hm : 0 < m) (x : ι) (w : Point ι) (A : Mask ι) :
    wire x (spread m w) (liftMask m A) ≤
      (A.filter (fun z => z x = 0)).card * m^(Fintype.card ι-1) := by
  let L := (liftMask m A).filter (fun r => r x = 0)
  let S := (A.filter (fun p => p x = 0)) ×ˢ patch m (x,false)
  have cut : ¬ Cross x Face (spread m w) (liftMask m A \ L) := by
    rintro ⟨p,hp,endPoint⟩
    clear endPoint
    induction hp with
    | start mem initial =>
      have h := mem_sdiff.mp mem
      exact h.2 (mem_filter.mpr ⟨h.1,initial⟩)
    | next _ _ _ ih => exact ih
  have sub : L ⊆ S.image (fun z => place m z.1 z.2) := by
    intro r hr
    obtain ⟨live,left⟩ := mem_filter.mp hr
    obtain ⟨p,hp,u,hu,rfl⟩ := mem_lift.mp live
    have hx : p x = 0 := block_coord (v:=0) hm ((mem_tile.mp hu).1 x) (by omega)
      (by simpa [place] using left)
    have ux : u x = 0 := by simpa [place,hx] using left
    have pu : u ∈ patch m (x,false) := by
      refine mem_patch.mpr ⟨ux,fun i hi => ?_⟩
      exact ((mem_tile.mp hu).2 i x hi).resolve_right (by unfold Middle; omega)
    exact mem_image.mpr ⟨(p,u),mem_product.mpr ⟨mem_filter.mpr ⟨hp,hx⟩,pu⟩,rfl⟩
  apply le_trans (wire_le (filter_subset _ _) cut)
  apply le_trans ((card_le_card sub).trans card_image_le)
  rw [show S = _ from rfl, card_product, card_patch]

namespace Figure6

def insertions : Mask Axis := {xyz 2 8 0,xyz 8 5 0}

private structure Node where
  index : ℕ
  offset : Site
  fee : ℕ

private def Node.pos (a : Node) : Site := place 1 (voxel a.index) a.offset

/-- Verify a unit tile point from its coarse bit and its three offsets,
or identify it as one of the two advertised added sites. -/
private def Node.Ok (a : Node) : Prop :=
  a.index < 70 ∧ (∀ i, 0 ≤ a.offset i ∧ a.offset i < 3) ∧
  ((a.fee = 0 ∧ (fb >>> a.index) &&& 1 = 1 ∧
      ∀ i j, i ≠ j → a.offset i = 1 ∨ a.offset j = 1) ∨
    (a.fee = 1 ∧ a.pos ∈ insertions))

private instance nodeDec (a : Node) : Decidable a.Ok := by unfold Node.Ok; infer_instance
private instance cornerDec (p q : Site) : Decidable (Corner p q) := by unfold Corner; infer_instance

private theorem Node.inside {a : Node} (h : a.Ok) : a.pos ∈ box (spread 1 dims) := by
  have hv : voxel a.index ∈ box dims := by
    apply mem_box.mpr
    intro i
    have := h.1
    rcases axes i with rfl | rfl | rfl <;> simp only [voxel,dims,xyz_x,xyz_y,xyz_z] <;> omega
  apply mem_box.mpr
  intro i
  have := mem_box.mp hv i
  have := h.2.1 i
  simp only [Node.pos,place,spread,Nat.cast_one]
  omega

private theorem Node.available {a : Node} (h : a.Ok) :
    a.pos ∈ liftMask 1 B ∨ (a.fee = 1 ∧ a.pos ∈ insertions) := by
  rcases h with ⟨hi,box,(⟨_,bit,offset⟩ | new)⟩
  · left
    apply mem_lift.mpr
    refine ⟨voxel a.index,mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr hi,bit⟩,rfl⟩,
      a.offset,mem_tile.mpr ⟨?_,?_⟩,rfl⟩
    · simpa using box
    · intro i j ne
      have := offset i j ne
      unfold Middle
      omega
  · exact .inr new

private theorem Node.price {a : Node} (h : a.Ok) :
    ∀ u, Cube m a.pos u → u ∈ liftMask m B ∨ a.fee = 1 := by
  intro u hu
  exact (Node.available h).imp (fun old => cube_lift old hu) And.left

private def head : Node := ⟨21,xyz 0 1 1,0⟩
private def tail : Node := ⟨48,xyz 2 1 1,0⟩
private def via : List Node :=
  [⟨21,xyz 1 0 1,0⟩,⟨14,xyz 2 2 0,1⟩,⟨15,xyz 0 1 1,0⟩,⟨15,xyz 1 0 1,0⟩,
   ⟨15,xyz 2 1 1,0⟩,⟨16,xyz 0 1 1,0⟩,⟨16,xyz 1 0 1,0⟩,⟨9,xyz 2 2 0,1⟩,
   ⟨10,xyz 0 1 1,0⟩,⟨10,xyz 1 0 1,0⟩,⟨10,xyz 2 1 1,0⟩,⟨11,xyz 0 1 1,0⟩,
   ⟨11,xyz 1 0 1,0⟩,⟨11,xyz 2 1 1,0⟩,⟨12,xyz 0 1 1,0⟩,⟨12,xyz 1 1 2,0⟩,
   ⟨47,xyz 1 1 0,0⟩,⟨47,xyz 2 1 1,0⟩,⟨48,xyz 0 1 1,0⟩,⟨48,xyz 1 0 1,0⟩]

private theorem good : head.Ok ∧ ∀ b ∈ via ++ [tail], b.Ok := by decide +kernel

private theorem chain : (head :: (via ++ [tail])).IsChain (fun a b => Corner a.pos b.pos) := by
  decide +kernel

private theorem follow (S : Node → ℕ → Prop)
    (step : ∀ a b k, S a k → Corner a.pos b.pos → b.Ok → S b (k+b.fee))
    (start : S head head.fee) : S tail 2 := by
  suffices ∀ (l : List Node) (a : Node) (k : ℕ),
      (a :: (l ++ [tail])).IsChain (fun p q => Corner p.pos q.pos) →
      (∀ b ∈ l ++ [tail], b.Ok) → S a k → S tail (k + ((l ++ [tail]).map Node.fee).sum) by
    exact this via head head.fee chain good.2 start
  intro l
  induction l with
  | nil =>
    intro a k path ok atA
    have h := step a tail k atA (List.isChain_cons_cons.mp path).1 (ok tail (by simp))
    simpa using h
  | cons b l ih =>
    intro a k path ok atA
    obtain ⟨adj,rest⟩ := List.isChain_cons_cons.mp path
    have next := step a b k atA adj (ok b (by simp))
    simpa only [List.cons_append,List.map_cons,List.sum_cons,add_assoc] using
      ih b _ rest (fun z hz => ok _ (List.mem_cons_of_mem _ hz)) next

/-- At scale one, the stated corrections themselves give a corner walk. -/
theorem unit_bridge : Cross 0 Corner (spread 1 dims) (liftMask 1 B ∪ insertions) := by
  have live {a : Node} (h : a.Ok) : a.pos ∈ liftMask 1 B ∪ insertions :=
    mem_union.mpr ((Node.available h).imp_right And.right)
  refine ⟨tail.pos,?_,by decide +kernel⟩
  exact follow (fun a _ => Reach 0 Corner (liftMask 1 B ∪ insertions) a.pos)
    (fun _ _ _ r adj hb => .next r (live hb) adj) (.start (live good.1) (by decide +kernel))

theorem scaled_bridge (hm : 0 < m) :
    gap 0 Corner (spread m dims) (liftMask m B) ≤ 2*m := by
  rw [Nat.mul_comm 2 m]
  have covered : Covered m 0 dims (liftMask m B) tail.pos 2 :=
    follow (fun a k => Covered m 0 dims (liftMask m B) a.pos k)
      (fun _ _ _ r adj hb => r.next hm adj (Node.inside hb) (Node.price hb))
      (Covered.start hm (Node.inside good.1) (by decide +kernel) (Node.price good.1))
  exact covered.finish hm (by decide +kernel) (lift_inside (inside fb))

/-- Both constants in Theorem 7 are attained by Figure 6 for all m ≥ 1. -/
theorem sharpness (hm : 0 < m) :
    wire 0 (spread m dims) (liftMask m A) = 2*m^2 ∧
    gap 0 Corner (spread m dims) (liftMask m B) = 2*m := by
  have card : Fintype.card Axis - 1 = 2 := by decide
  have contacts : (A.filter (fun z => z 0 = 0)).card = 2 := by decide +kernel
  constructor
  · apply le_antisymm
    · simpa only [contacts,card] using contact_cut hm 0 dims A
    · have h := wire_lift hm 0 dims A
      rwa [card,base_distances.1,mul_comm] at h
  · apply le_antisymm (scaled_bridge hm)
    have h := gap_lift (by decide : Fintype.card Axis ≤ 3) hm 0 positive
      (show B ⊆ box dims from inside fb)
    rwa [base_distances.2,mul_comm] at h

end Figure6
end Diffraction.Routing
