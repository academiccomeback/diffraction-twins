import Diffraction.General.Mixed

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Pointwise


/-! The two sparse horizontal inputs. A response may lie in only
one channel or in both channels depending on the two source labels. -/
variable {k n : ℕ}

theorem extract_column {p : XY} {i : ℤ} (hi : i ∈ Columns p) :
    ∃ j : ℤ, atXY p i j ≠ 0 := by
  by_contra! e
  exact (Finsupp.mem_support_iff.mp hi) (AddMonoidAlgebra.ext (Finsupp.ext fun j => e j))

theorem seed_columns (b : Bool) :
    Columns (turn (seed b)) ⊆ (range 12).image (fun x : ℕ => -(x:ℤ)) := by
  intro i hi
  obtain ⟨j,hj⟩ := extract_column hi
  rw [atXY_turn] at hj
  have h := seed_box b _ _ hj
  exact mem_image.mpr ⟨(-i).toNat,mem_range.mpr (by omega),by omega⟩

theorem delta_columns (p : XY) (E : Changes) :
    Columns (delta p E) ⊆ E.image (fun a => (a.1:ℤ)) := by
  intro i hi
  obtain ⟨j,hj⟩ := extract_column hi
  rw [delta,atXY_sum] at hj
  obtain ⟨a,ha,han⟩ := exists_ne_zero_of_sum_ne_zero hj
  refine mem_image.mpr ⟨a,ha,?_⟩
  rw [dot_at] at han
  split at han
  · tauto
  · contradiction

def response (b : Bool) (p : XY) (E : Changes) : XY := turn (seed b) * delta p E

def supportOK (n : ℕ) (u : XY) := ∀ i ∈ Columns u, -11 ≤ i ∧ i ≤ 12*(n:ℤ)-1

theorem response_size (b : Bool) (p : XY) (E : Changes) :
    (Columns (response b p E)).card ≤ 12*E.card := by
  refine (card_le_card (support_coeff_mul_subset _ _)).trans
    (card_add_le.trans (Nat.mul_le_mul ?_ ?_))
  · exact (card_le_card (seed_columns b)).trans (card_image_le.trans (le_of_eq (card_range _)))
  exact (card_le_card (delta_columns p E)).trans card_image_le

theorem response_support (b : Bool) (p : XY) {E : Changes} (he : inside (12*n) (9*n) E) :
    supportOK n (response b p E) := by
  intro i hi
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (support_coeff_mul_subset _ _ hi)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (seed_columns b hx)
  obtain ⟨f,hf,rfl⟩ := mem_image.mp (delta_columns p E hy)
  have := (he f hf).1
  rw [mem_range] at ha
  omega

theorem sub_size (u v : XY) : (Columns (u-v)).card ≤ (Columns u).card + (Columns v).card := by
  simp only [Columns,coeff_sub]
  exact (card_le_card Finsupp.support_sub).trans (card_union_le _ _)

theorem sub_support {u v : XY} (hu : supportOK n u) (hv : supportOK n v) :
    supportOK n (u-v) := by
  intro i hi
  rw [Columns,coeff_sub] at hi
  exact (mem_union.mp (Finsupp.support_sub hi)).elim (hu i) (hv i)

theorem response_injective (b : Bool) (p : XY) : Function.Injective (response b p) := by
  have h : turn (seed b) ≠ 0 := fun e => seed_ne b (by simpa using congrArg turn e)
  intro E F he
  exact delta_injective p (mul_left_cancel₀ h he)

@[simp] theorem response_zero (b : Bool) (p : XY) (E : Changes) :
    response b p E = 0 ↔ E = ∅ := by
  have h : response b p ∅ = 0 := by simp [response,delta]
  rw [← h]
  exact (response_injective b p).eq_iff

def channel (t b : Bool) (p : XY) (E : Changes) : XY :=
  if t = b then response b p E else 0

theorem channel_support (t b : Bool) (p : XY) {E : Changes} (he : inside (12*n) (9*n) E) :
    supportOK n (channel t b p E) := by
  unfold channel
  split
  · exact response_support b p he
  · simp [supportOK,Columns]

theorem channel_size (b : Bool) (p : XY) (E : Changes) :
    (Columns (channel false b p E)).card + (Columns (channel true b p E)).card ≤ 12*E.card := by
  cases b <;> simpa [channel,Columns] using response_size _ p E

def distinguish (b c : Bool) (E G : Changes) := (b ≠ c ∨ E ≠ G) ∧ (E ≠ ∅ ∨ G ≠ ∅)

theorem channel_ne (b c : Bool) (p : Bool → XY) {E G : Changes} (sep : distinguish b c E G) :
    channel false b (p b) E - channel false c (p c) G ≠ 0 ∨
    channel true b (p b) E - channel true c (p c) G ≠ 0 := by
  by_cases h : b = c
  · subst c
    have ne := sub_ne_zero.mpr ((response_injective b (p b)).ne (sep.1.resolve_left (by simp)))
    cases b <;> simp [channel,ne]
  · cases b <;> cases c <;> first | contradiction | simpa [channel,or_comm] using sep.2


theorem horiz_dual (d : Word n) :
    single (spanX n) 1 * turn (horizR d) = horiz d := by
  rw [horiz_reversal,map_mul,turn_turn,turn_single,← mul_assoc,single_mul_single,
    add_neg_cancel,map_one,mul_one]
  change 1 * horiz d = horiz d
  exact one_mul _

theorem channel_decompose (d : Word n) (b : Bool) (p : XY) (E : Changes) :
    single (spanX n) 1 * (turn (strip b d) * delta p E) =
    horizR d * channel false b p E + horiz d * channel true b p E := by
  cases b
  · simp only [strip,channel,response,map_mul,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
      mul_zero,add_zero,horiz_reversal]
    ring
  · simp only [strip,channel,response,map_mul,Bool.false_eq_true,↓reduceIte,
      mul_zero,zero_add]
    rw [← horiz_dual d]
    ring

theorem mixed_columns (d : Word n) (hd : HGood k d) (b c : Bool) (p : Bool → XY)
    {E G : Changes} (he : E ∈ possible (12*n) (9*n) k) (hg : G ∈ possible (12*n) (9*n) k)
    (sep : distinguish b c E G) :
    k < (Columns (mixed d b c (p b) (p c) E G)).card := by
  let F := mixed d b c (p b) (p c) E G
  have sz : (Columns (single (spanX n) 1 * F)).card ≤ (Columns F).card :=
    (card_le_card (support_coeff_single_mul_subset F 1 (spanX n))).trans card_image_le
  refine lt_of_lt_of_le ?_ sz
  dsimp only [F,mixed]
  rw [mul_sub,channel_decompose,channel_decompose,add_sub_add_comm,← mul_sub,← mul_sub]
  obtain ⟨ei,ec⟩ := possible_iff.mp he
  obtain ⟨gi,gc⟩ := possible_iff.mp hg
  refine hd _ _ (channel_ne b c p sep) ?_
    (sub_support (channel_support _ _ _ ei) (channel_support _ _ _ gi))
    (sub_support (channel_support _ _ _ ei) (channel_support _ _ _ gi))
  have := channel_size b (p b) E
  have := channel_size c (p c) G
  refine (Nat.add_le_add (sub_size _ _) (sub_size _ _)).trans ?_
  omega

end Diffraction.General
