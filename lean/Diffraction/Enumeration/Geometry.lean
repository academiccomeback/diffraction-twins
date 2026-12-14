import Diffraction.Routing.Bridge
import Diffraction.Enumeration.Masks

/-! Necessary shape and occupancy bounds for the enumeration. Work with
actual cuts, bridges, and ordered unit displacements in a finite box. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Finset Routing Function
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι}
  {w p q : Point ι} {A B : Routing.Mask ι} {k : ℤ}

omit [DecidableEq ι] in
theorem wire_live (h : 0 < wire x w A) : Cross x Face w A := by
  by_contra no
  have cut : ¬ Cross x Face w (A \ ∅) := by simpa using no
  have n := wire_le (empty_subset A) cut
  simp only [card_empty] at n
  omega

theorem gap_dead (hb : B ⊆ box w) (h : 0 < gap x Face w B) : ¬ Cross x Face w B := by
  intro yes
  have conn : ConnectedWith x Face w (free ι) B 0 := by
    rw [ConnectedWith,scope_free,inter_eq_left.mpr hb]
    exact ⟨∅,empty_subset _,rfl,by simpa using yes⟩
  exact h.not_ge conn.lower

omit [DecidableEq ι] in
theorem column_bound (lo : 0 ≤ k) (hi : k < w x) (A : Routing.Mask ι) :
    wire x w A ≤ (A.filter (fun p => p x = k)).card := by
  apply wire_le (filter_subset _ _)
  rintro ⟨p,path,e⟩
  suffices p x < k by omega
  clear e
  induction path with
  | @start p hp left =>
    obtain ⟨mem,out⟩ := mem_sdiff.mp hp
    have ne : p x ≠ k := fun h => out (mem_filter.mpr ⟨mem,h⟩)
    omega
  | @next p q _ hq adj ih =>
    obtain ⟨mem,out⟩ := mem_sdiff.mp hq
    have ne : q x ≠ k := fun h => out (mem_filter.mpr ⟨mem,h⟩)
    have := (face_corner adj).2 x
    omega

omit [DecidableEq ι] in
theorem wire_population (x : ι) (w : Point ι) (A : Routing.Mask ι) :
    (w x).toNat * wire x w A ≤ A.card := by
  calc
    _ = ∑ _k ∈ Ico (0:ℤ) (w x), wire x w A := by simp
    _ ≤ ∑ k ∈ Ico (0:ℤ) (w x), (A.filter (fun p => p x = k)).card :=
      sum_le_sum (fun k hk => column_bound (mem_Ico.mp hk).1 (mem_Ico.mp hk).2 A)
    _ ≤ A.card := by
      rw [sum_card_fiberwise_eq_card_filter A _ (fun p => p x)]
      exact card_filter_le _ _

def unitStep (x : ι) : Point ι := fun i => if i = x then 1 else 0

def bonds (x : ι) (A : Routing.Mask ι) := A.filter fun p => p + unitStep x ∈ A

theorem seam_bound (lo : 0 ≤ k) (hi : k+1 < w x) (A : Routing.Mask ι) :
    wire x w A ≤ ((bonds x A).filter (fun p => p x = k)).card := by
  apply wire_le ((filter_subset _ _).trans (filter_subset _ _))
  rintro ⟨p,path,e⟩
  suffices p x ≤ k by omega
  clear e
  induction path with
  | start _ left => omega
  | @next p q prev hq adj ih =>
    by_contra! over
    obtain ⟨mem,out⟩ := mem_sdiff.mp prev.mem
    have := (face_corner adj).2 x
    have e : p + unitStep x = q := by
      obtain ⟨i,_,rest⟩ := adj
      have ie : i = x := by
        by_contra ne
        have := rest x (Ne.symm ne)
        omega
      subst i
      funext j
      by_cases he : j = x
      · subst j
        simp only [Pi.add_apply,unitStep,if_true]
        omega
      · simp [unitStep,he,rest j he]
    apply out
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem,e.symm ▸ (mem_sdiff.mp hq).1⟩,by omega⟩

theorem bonds_corr (x : ι) (A : Routing.Mask ι) :
    (bonds x A).card = correlation A (unitStep x) := by
  refine card_bij' (fun p _ => (p+unitStep x,p)) (fun z _ => z.2) ?_ ?_ (fun _ _ => rfl) ?_
  · intro p hp
    obtain ⟨mem,right⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨right,mem⟩,by simp⟩
  · intro z hz
    obtain ⟨both,e⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_product.mp both).2,by rw [e,add_sub_cancel]; exact (mem_product.mp both).1⟩
  · intro z hz
    have e := (mem_filter.mp hz).2
    exact Prod.ext (by simp [e]) rfl

theorem wire_bonds (x : ι) (w : Point ι) (A : Routing.Mask ι) :
    (w x-1).toNat * wire x w A ≤ correlation A (unitStep x) := by
  rw [← bonds_corr]
  calc
    _ = ∑ _k ∈ Ico (0:ℤ) (w x-1), wire x w A := by simp
    _ ≤ ∑ k ∈ Ico (0:ℤ) (w x-1), ((bonds x A).filter (fun p => p x = k)).card := by
      apply sum_le_sum
      intro k hk
      have h := mem_Ico.mp hk
      exact seam_bound h.1 (by omega) A
    _ ≤ (bonds x A).card := by
      rw [sum_card_fiberwise_eq_card_filter (bonds x A) _ (fun p => p x)]
      exact card_filter_le _ _

/-- Transverse coordinates are represented by their left endpoints. -/
def rows (x : ι) (w : Point ι) := box (update w x 1)
def row (x : ι) (w p : Point ι) := (Ico (0:ℤ) (w x)).image fun a => update p x a

theorem card_row (x : ι) (w p : Point ι) : (row x w p).card = (w x).toNat := by
  have inj : Injective (fun a : ℤ => update p x a) := by
    intro a b e
    simpa using congrFun e x
  rw [row,card_image_of_injective _ inj,Int.card_Ico,sub_zero]

theorem rows_card (x : ι) (w : Point ι) :
    (rows x w).card = ∏ i ∈ univ.erase x, (w i).toNat := by
  rw [rows,box,Fintype.card_piFinset,← mul_prod_erase _ _ (mem_univ x)]
  simp only [Int.card_Ico,update_self,sub_zero,Int.toNat_one,one_mul]
  exact prod_congr rfl (fun i hi => by rw [update_of_ne (mem_erase.mp hi).1])

theorem row_inside (hp : p ∈ rows x w) : row x w p ⊆ box w := by
  intro q hq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
  apply mem_box.mpr
  intro i
  by_cases he : i = x
  · simpa [he] using mem_Ico.mp ha
  · have h := mem_box.mp hp i
    simpa [he] using h

theorem start_row (hp : p ∈ box w) (x : ι) : update p x 0 ∈ rows x w := by
  apply mem_box.mpr
  intro i
  by_cases he : i = x
  · simp [he]
  · simpa [he] using mem_box.mp hp i

theorem row_cross (pos : 0 < w x) (p : Point ι) : Cross x Face w (row x w p) := by
  have reach : ∀ j : ℤ, 0 ≤ j → j < w x → Reach x Face (row x w p) (update p x j) := by
    intro j hj
    induction j, hj using Int.leInduction with
    | base =>
      intro lo
      exact .start (mem_image_of_mem _ (mem_Ico.mpr ⟨le_rfl,lo⟩)) (update_self _ _ _)
    | succ j hj ih =>
      intro hi
      refine .next (ih (by omega)) (mem_image_of_mem _ (mem_Ico.mpr ⟨by omega,hi⟩))
        ⟨x,.inl (by simp),fun i he => by simp [he]⟩
  exact ⟨_,reach (w x-1) (by omega) (by omega),by simp⟩

theorem gap_row (pos : 0 < w x) (hb : B ⊆ box w) (hp : p ∈ rows x w) :
    (row x w p ∩ B).card + gap x Face w B ≤ (w x).toNat := by
  have connected : ConnectedWith x Face w (free ι) B (row x w p \ B).card := by
    rw [ConnectedWith,scope_free,inter_eq_left.mpr hb]
    refine ⟨row x w p \ B,sdiff_subset_sdiff (row_inside hp) (Subset.refl _),rfl,?_⟩
    obtain ⟨q,path,exit⟩ := row_cross pos p
    refine ⟨q,path.mono ?_,exit⟩
    intro r hr
    by_cases old : r ∈ B
    · exact mem_union_left _ old
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hr,old⟩)
  rw [add_comm,← card_row x w p,← card_sdiff_add_card_inter (row x w p) B]
  exact Nat.add_le_add_right connected.lower _

theorem gap_population (pos : 0 < w x) (hb : B ⊆ box w) :
    B.card + (rows x w).card * gap x Face w B ≤ (rows x w).card * (w x).toNat := by
  have total := sum_le_sum (s:=rows x w) fun p hp => gap_row pos hb hp
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at total
  have partition : B.card ≤ ∑ p ∈ rows x w, (row x w p ∩ B).card := by
    let f := fun p : Point ι => update p x 0
    have sub : B ⊆ B.filter (fun p => f p ∈ rows x w) :=
      fun _ hp => mem_filter.mpr ⟨hp,start_row (hb hp) x⟩
    apply (card_le_card sub).trans
    rw [← sum_card_fiberwise_eq_card_filter]
    apply sum_le_sum
    intro p _
    apply card_le_card
    intro z hz
    obtain ⟨mem,rfl⟩ := mem_filter.mp hz
    exact mem_inter.mpr ⟨mem_image.mpr ⟨z x,mem_Ico.mpr (mem_box.mp (hb mem) x),
      by simp [f]⟩,mem⟩
  omega

theorem bond_row (hb : B ⊆ box w) (hp : p ∈ bonds x B) :
    2 ≤ (row x w (update p x 0) ∩ B).card := by
  obtain ⟨old,next⟩ := mem_filter.mp hp
  have neq : p ≠ p + unitStep x := by
    intro e
    have h := congrFun e x
    simp [unitStep] at h
  apply one_lt_card.mpr
  refine ⟨p,mem_inter.mpr ⟨?_,old⟩,p+unitStep x,mem_inter.mpr ⟨?_,next⟩,neq⟩
  · exact mem_image.mpr ⟨p x,mem_Ico.mpr (mem_box.mp (hb old) x),by simp⟩
  · refine mem_image.mpr ⟨(p+unitStep x) x,mem_Ico.mpr (mem_box.mp (hb next) x),?_⟩
    funext i
    by_cases h : i = x <;> simp [h,unitStep]

structure Robust (x : ι) (w : Point ι) (A B : Routing.Mask ι) : Prop where
  positive : ∀ i, 0 < w i
  insideA : A ⊆ box w
  insideB : B ⊆ box w
  same : Homometric A B
  contacts : Match x w A B
  wireBound : 2 ≤ wire x w A
  gapBound : 2 ≤ gap x Face w B

theorem Robust.live (h : Robust x w A B) : Cross x Face w A :=
  wire_live (lt_of_lt_of_le (by decide : 0 < 2) h.wireBound)

theorem Robust.dead (h : Robust x w A B) : ¬ Cross x Face w B :=
  gap_dead h.insideB (lt_of_lt_of_le (by decide : 0 < 2) h.gapBound)

theorem Robust.width (h : Robust x w A B) : 4 ≤ w x := by
  obtain ⟨p,path,_⟩ := h.live
  have lower := h.gapBound
  have rough := gap_row (h.positive x) h.insideB (start_row (h.insideA path.mem) x)
  have pos : 0 < (w x-1).toNat := by omega
  have many := wire_bonds x w A
  rw [h.same,← bonds_corr] at many
  have live := h.wireBound
  have existsBond := card_pos.mp ((Nat.mul_pos pos (by omega : 0 < wire x w A)).trans_le many)
  obtain ⟨q,hq⟩ := existsBond
  have rowLower := bond_row h.insideB hq
  have rowUpper := gap_row (h.positive x) h.insideB (start_row (h.insideB (mem_filter.mp hq).1) x)
  omega

theorem Robust.bounds (h : Robust x w A B) :
    2*(w x).toNat ≤ A.card ∧ A.card = B.card ∧
      B.card ≤ ((w x).toNat-2) * (rows x w).card := by
  refine ⟨?_,population h.same,?_⟩
  · rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ h.wireBound).trans (wire_population _ _ _)
  · have up := gap_population (h.positive x) h.insideB
    have extra := Nat.mul_le_mul_left (rows x w).card h.gapBound
    rw [Nat.mul_comm,Nat.mul_sub]
    omega

theorem Robust.shape (h : Robust x w A B) :
    4 ≤ (w x).toNat ∧ 2*(w x).toNat ≤ ((w x).toNat-2) * ∏ i ∈ univ.erase x, (w i).toNat := by
  rw [← rows_card]
  obtain ⟨lo,eq,hi⟩ := h.bounds
  have := h.width
  omega

theorem Robust.transverse (h : Robust x w A B) : 3 ≤ (rows x w).card := by
  have bound := h.shape.2
  rw [← rows_card] at bound
  have := h.width
  by_contra! small
  have e := Nat.mul_le_mul_left ((w x).toNat-2) (show (rows x w).card ≤ 2 by omega)
  omega

end Diffraction.Enumeration
