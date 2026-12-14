import Diffraction.Family.Histogram
import Diffraction.Family.Electrical

/-! Universal area obstructions from cell counts and horizontal bonds. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family
open General Finset
open Barrier (Board Reach crosses edited Edits)
variable {w h r s : ℕ} {p q : XY}

/-- Every face crossing uses a horizontal bond across each seam. -/
private theorem stop_at_seam {P : Board} {a : ℕ} (block : ∀ j, ¬(P a j ∧ P (a+1) j))
    {x y : ℕ} (path : Reach P x y) : x ≤ a := by
  have last {u v} (h : Reach P u v) : P u v := by cases h <;> assumption
  induction path with
  | start => omega
  | @step x y i j q hp near ih =>
    by_contra! bad
    have e : x = a ∧ i = a+1 ∧ j = y := by omega
    rw [e.2.1,e.2.2] at hp
    exact block y ⟨e.1 ▸ last q,hp⟩

/-- Delete every left endpoint at one seam. At distance zero this deletes
all occupied sites in a column. -/
theorem wire_count (hp : InBox w h p) (live : WireAtLeast crosses (occupied p) w h r)
    (d : ℕ) (hd : d ≤ 1) (x : ℕ) (hx : x+d < w) :
    r ≤ (columnSites (pairs d (occupied p)) h x).card := by
  let P := occupied p
  let S := columnSites (pairs d P) h x
  let E : Edits := S.image (fun y => (x,y))
  have bounds : Within w h E := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact ⟨by dsimp; omega,(columnSites_mem.mp hy).1⟩
  have del (a b : ℕ) (he : (a,b) ∈ E) : P a b := by
    obtain ⟨j,hj,eq⟩ := mem_image.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact (columnSites_mem.mp hj).2.1
  have left (a b : ℕ) (ha : edited P E a b) : P a b ∧ (a,b) ∉ E :=
    ha.resolve_right (fun he => he.1 (del a b he.2))
  have block (j : ℕ) : ¬(edited P E x j ∧ edited P E (x+d) j) := by
    rintro ⟨hj,hj'⟩
    obtain ⟨occ,miss⟩ := left x j hj
    exact miss (mem_image.mpr ⟨j,columnSites_mem.mpr
      ⟨(occupied_bound hp occ).2,occ,(left _ _ hj').1⟩,rfl⟩)
  by_contra! small
  obtain ⟨y,path⟩ := live E bounds (card_image_le.trans_lt small)
  rcases show d = 0 ∨ d = 1 by omega with rfl | rfl
  · have empty (j) (hj : edited P E x j) : False := block j ⟨hj,hj⟩
    have := Barrier.barrier empty path
    omega
  · have := stop_at_seam block path
    omega

/-- Filling the missing cells in a single row creates a path. -/
theorem gap_count (hw : 0 < w) (dead : GapAtLeast crosses (occupied q) w h s)
    (y : ℕ) (hy : y < h) : (rowSites (occupied q) w y).card + s ≤ w := by
  let P := occupied q
  let S := range w \ rowSites P w y
  let E : Edits := S.image (fun x => (x,y))
  have bounds : Within w h E := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact ⟨mem_range.mp (mem_sdiff.mp hx).1,hy⟩
  have row (x : ℕ) (hx : x < w) : edited P E x y := by
    by_cases bit : P x y
    · left
      refine ⟨bit,?_⟩
      intro he
      obtain ⟨i,hi,eq⟩ := mem_image.mp he
      have : i = x := congrArg Prod.fst eq
      subst i
      exact (mem_sdiff.mp hi).2 (rowSites_mem.mpr ⟨hx,bit⟩)
    · right
      exact ⟨bit,mem_image.mpr ⟨x,mem_sdiff.mpr ⟨mem_range.mpr hx,
        fun h => bit (rowSites_mem.mp h).2⟩,rfl⟩⟩
  have enough : s ≤ S.card := by
    by_contra! small
    apply dead E bounds (card_image_le.trans_lt small)
    exact ⟨y,Barrier.row (.start (row 0 hw)) (Nat.zero_le _) (fun i _ hi => row i (by omega))⟩
  have sub : rowSites (occupied q) w y ⊆ range w :=
    fun _ hi => mem_range.mpr (rowSites_mem.mp hi).1
  change s ≤ (range w \ rowSites (occupied q) w y).card at enough
  rw [card_sdiff_of_subset sub, card_range] at enough
  have le := card_le_card sub
  rw [card_range] at le
  omega

/-- In a nonempty row the last occupied site has no bond to its right. -/
private theorem row_bonds (hq : InBox w h q) (y : ℕ) :
    (rowSites (pairs 1 (occupied q)) w y).card ≤ (rowSites (occupied q) w y).card - 1 := by
  let S := rowSites (occupied q) w y
  let T := rowSites (pairs 1 (occupied q)) w y
  have sub : T ⊆ S := by
    intro i hi
    obtain ⟨hi,h₁,_⟩ := rowSites_mem.mp hi
    exact rowSites_mem.mpr ⟨hi,h₁⟩
  change T.card ≤ S.card-1
  rcases S.eq_empty_or_nonempty with hz | hs
  · have le := card_le_card sub
    rw [hz,card_empty] at le
    omega
  have strict : T.card < S.card := by
    apply card_lt_card
    apply (ssubset_iff_of_subset sub).mpr
    let a := S.max' hs
    refine ⟨a,S.max'_mem hs,?_⟩
    intro he
    have hb : occupied q (a+1) y := (rowSites_mem.mp he).2.2
    have mem : a+1 ∈ S := rowSites_mem.mpr ⟨(occupied_bound hq hb).1,hb⟩
    have : a+1 ≤ a := le_max' _ _ mem
    omega
  omega

/-- Count distances zero and one first by columns of the crossing mask
and then by rows of its homometric partner. -/
theorem area_counts (hw : 0 < w) (hp : InBox w h p) (hq : InBox w h q)
    (bp : Binary p) (bq : Binary q) (eq : corr p = corr q)
    (live : WireAtLeast crosses (occupied p) w h r)
    (dead : GapAtLeast crosses (occupied q) w h s)
    (d : ℕ) (hd : d ≤ 1) : r * (w-d) ≤ (w-s-d) * h := by
  calc
    _ = ∑ _ ∈ range (w-d), r := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ range (w-d), (columnSites (pairs d (occupied p)) h x).card :=
      sum_le_sum (fun x hx => wire_count hp live d hd x (by have := mem_range.mp hx; omega))
    _ ≤ ∑ x ∈ range w, (columnSites (pairs d (occupied p)) h x).card :=
      sum_le_sum_of_subset (range_mono (Nat.sub_le _ _))
    _ = ∑ y ∈ range h, (rowSites (pairs d (occupied q)) w y).card := conserve hp hq bp bq eq d
    _ ≤ ∑ _ ∈ range h, (w-s-d) := by
      apply sum_le_sum
      intro y hy
      have hrow := gap_count hw dead y (mem_range.mp hy)
      rcases show d = 0 ∨ d = 1 by omega with rfl | rfl
      · rw [pairs_zero]
        omega
      · have := row_bonds hq y
        omega
    _ = _ := by simp [Nat.mul_comm]

private theorem area_amgm (w s : ℝ) (hs : 0 ≤ s) (hw : 0 < w-s-1) :
    2*s + 1 + 2*Real.sqrt (s*(s+1)) ≤ w*(w-1)/(w-s-1) := by
  rw [le_div_iff₀ hw]
  have h := Real.sq_sqrt (show 0 ≤ s*(s+1) by positivity)
  nlinarith [sq_nonneg (w-s-1-Real.sqrt (s*(s+1)))]

/-- The elementary and bond-count lower bounds hold for all finite planar
binary pairs with the given face-contact budgets. -/
theorem area_lower (hw : 0 < w) (hr : 0 < r) (hs : 0 < s)
    (hp : InBox w h p) (hq : InBox w h q)
    (bp : Binary p) (bq : Binary q) (eq : corr p = corr q)
    (live : WireAtLeast crosses (occupied p) w h r)
    (dead : GapAtLeast crosses (occupied q) w h s) :
    4*r*s ≤ w*h ∧ s+2 ≤ w ∧
    (r:ℝ) * w * (w-1) / (w-s-1) ≤ (w:ℝ) * h ∧
    (r:ℝ) * (2*s+1+2*Real.sqrt ((s:ℝ)*(s+1))) ≤ (w:ℝ) * h := by
  have cells : r*w ≤ (w-s)*h := by
    simpa only [Nat.sub_zero] using area_counts hw hp hq bp bq eq live dead 0 (by decide)
  have bonds := area_counts hw hp hq bp bq eq live dead 1 (by decide)
  have sw : s < w := by
    have h₀ : 0 < (w-s)*h := (Nat.mul_pos hr hw).trans_le cells
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad,zero_mul] at h₀
    omega
  have wide : s+2 ≤ w := by
    have h₁ : 0 < (w-s-1)*h := (Nat.mul_pos hr (by omega)).trans_le bonds
    by_contra! bad
    rw [show w-s-1 = 0 by omega, zero_mul] at h₁
    omega
  refine ⟨?_,wide,?_⟩
  · have c : (r:ℤ)*w ≤ ((w:ℤ)-s)*h := by
      rw [← Nat.cast_sub sw.le]
      exact_mod_cast cells
    have e := Barrier.area_lower (r := r) (s := s) (w := w) (h := h)
      (by omega) (by omega) (le_refl _) c (by omega)
    exact_mod_cast e
  · have den : 0 < (w:ℝ)-s-1 := by
      have lw : (s:ℝ)+2 ≤ w := by exact_mod_cast wide
      linarith
    have b : (r:ℝ) * (w-1) ≤ ((w:ℝ)-s-1)*h := by
      have b' : ((r*(w-1):ℕ):ℝ) ≤ (((w-s-1)*h:ℕ):ℝ) := by exact_mod_cast bonds
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hw,
        Nat.cast_sub (show 1 ≤ w-s by omega),Nat.cast_sub sw.le,Nat.cast_one] at b'
      exact b'
    have ratio : (r:ℝ) * w * (w-1) / (w-s-1) ≤ (w:ℝ) * h := by
      rw [div_le_iff₀ den]
      calc
        _ = (w:ℝ)*(r*(w-1)) := by ring
        _ ≤ (w:ℝ)*((w-s-1)*h) := mul_le_mul_of_nonneg_left b (by positivity)
        _ = _ := by ring
    refine ⟨ratio,le_trans ?_ ratio⟩
    rw [mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (area_amgm _ _ (by positivity) den) (by positivity)

end Diffraction.Family
