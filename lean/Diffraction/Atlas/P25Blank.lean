import Diffraction.Atlas.P25Jobs

/-! If neither contact is occupied, deleting all the original electrodes
leaves at most two edits on each side. A disjoint pair of sets of
autocorrelation residues excludes even optical equality. -/
set_option autoImplicit false
namespace Diffraction.Atlas.P25
open Finset Routing Enumeration Enumeration.Manifest Enumeration.Grid

def boundary (s : Shape) : ℕ := loX s ||| hiX s
def strip (s : Shape) (m : ℕ) : ℕ := m &&& (board s ^^^ boundary s)
def paid (s : Shape) (m : ℕ) : ℕ := mass s.volume (m &&& boundary s)

/-- Reuse the contribution of each single toggle when computing pairs. -/
def single (s : Shape) (m : ℕ) (back : Bool) : ℕ → ℕ
  | 0 => lump s back (m ^^^ bit 0)
  | i+1 => lump s back (m ^^^ bit (i+1))

def pair (s : Shape) (m i j : ℕ) (back : Bool) :=
  single s m back i + single s m back j - lump s back m

def signatures (s : Shape) (m d : ℕ) : ℕ :=
  bit (history s m % d) ||| row (fun i => if (boundary s).testBit i then 0 else
    bit (single s m false i * single s m true i % d) |||
      row (fun j => if (boundary s).testBit j then 0 else
        bit (pair s m i j false * pair s m i j true % d)) i) s.volume

noncomputable section
variable {x : Entry} {s : Shape} {m d k : ℕ} {A B : Routing.Mask Axis}

theorem single_eq (s : Shape) (m : ℕ) (back : Bool) (i : ℕ) :
    single s m back i = lump s back (m ^^^ bit i) := by cases i <;> rfl

theorem pair_eq (s : Shape) (m i j : ℕ) (back : Bool) (ne : i ≠ j) :
    pair s m i j back = lump s back (m ^^^ (bit i ^^^ bit j)) := by
  rw [pair,single_eq,single_eq]
  suffices h : lump s back (m ^^^ bit i) + lump s back (m ^^^ bit j) =
      lump s back (m ^^^ (bit i ^^^ bit j)) + lump s back m by omega
  simp only [lump,total_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  by_cases e : i = l
  · have f : j ≠ l := fun h => ne (e.trans h.symm)
    simp [Nat.testBit_xor,bit_eq,e,f]
  · simp [Nat.testBit_xor,bit_eq,Nat.testBit_two_pow,e,add_comm]

theorem cost (no : ¬ HasEnd s A) (m : ℕ) :
    distance (pixels s m) A = paid s m + distance (pixels s (strip s m)) A := by
  let F := pixels s (boundary s)
  have vacant (p : Point Axis) (hp : p ∈ F) : p ∉ A := by
    unfold F at hp
    rw [boundary,in_or,left_iff,right_iff] at hp
    exact fun h => no ⟨p,h,hp.imp And.right And.right⟩
  unfold distance paid
  rw [mass_ok,← card_union_of_disjoint]
  · congr 1
    ext p
    simp only [strip,mem_union,mem_sdiff,mem_remove]
    rw [in_and]
    have ne := vacant p
    unfold F at ne
    tauto
  · refine disjoint_left.mpr ?_
    intro p hp h
    obtain ⟨_,touch⟩ := in_and.mp hp
    have := vacant p touch
    simp only [strip,mem_union,mem_sdiff,mem_remove] at h
    tauto

private theorem covered {t : ℕ} (hm : pixels s t = A)
    (h : (signatures s m d).testBit (history s t % d) = true) :
    ∃ t, pixels s t = A ∧ (signatures s m d).testBit (history s t % d) = true :=
  ⟨_,hm,h⟩

theorem covers (insideA : A ⊆ box (dims s)) (no : ¬ HasEnd s A)
    (h : distance (pixels s (strip s m)) A ≤ 2) (d : ℕ) :
    ∃ t, pixels s t = A ∧ (signatures s (strip s m) d).testBit (history s t % d) = true := by
  let m := strip s m
  let E := (pixels s m \ A) ∪ (A \ pixels s m)
  have sub : E ⊆ box (dims s) := union_subset (sdiff_subset.trans (inside _ _))
    (sdiff_subset.trans insideA)
  have away (p : Point Axis) (hp : p ∈ E) : (boundary s).testBit (pos s p) = false := by
    apply Bool.eq_false_iff.mpr
    intro q
    have on := (lit (m:=boundary s) (sub hp)).mpr q
    rcases mem_union.mp hp with hp | hp
    · exact (mem_remove.mp (mem_sdiff.mp hp).1).2 on
    · rw [boundary,in_or,left_iff,right_iff] at on
      exact no ⟨p,(mem_sdiff.mp hp).1,on.imp And.right And.right⟩
  have rep (n : ℕ) (e : pixels s n = E) : pixels s (m ^^^ n) = A := by
    ext p
    rw [in_xor,e]
    simp only [E,mem_union,mem_sdiff]
    tauto
  have both (p q : Point Axis) (hp : p ∈ box (dims s)) (hq : q ∈ box (dims s))
      (e : E = {p,q}) (lt : pos s q < pos s p) :
      ∃ t, pixels s t = A ∧ (signatures s m d).testBit (history s t % d) = true := by
    apply covered (t := m ^^^ (bit (pos s p) ^^^ bit (pos s q)))
    · apply rep
      have ne : p ≠ q := fun eq => lt.ne (congrArg (pos s) eq.symm)
      ext z
      rw [in_xor,pixels_one (pos_lt hp),pixels_one (pos_lt hq),voxel_pos hp,voxel_pos hq,e]
      simp only [mem_insert,mem_singleton]
      grind
    · rw [signatures,Nat.testBit_or,Bool.or_eq_true]
      refine .inr ((row_iff _ _ _).mpr ⟨_,pos_lt hp,?_⟩)
      rw [if_neg (by simp [away p (by simp [e])]),Nat.testBit_or,Bool.or_eq_true]
      refine .inr ((row_iff _ _ _).mpr ⟨_,lt,?_⟩)
      rw [if_neg (by simp [away q (by simp [e])]),test_bit,pair_eq _ _ _ _ _ lt.ne',
        pair_eq _ _ _ _ _ lt.ne']
      rfl
  change E.card ≤ 2 at h
  rcases (show E.card = 0 ∨ E.card = 1 ∨ E.card = 2 by omega) with zero | one | two
  · apply covered (t := m)
    · have eq := card_eq_zero.mp zero
      ext p
      have hp : p ∉ E := by rw [eq]; simp
      simp only [E,mem_union,mem_sdiff] at hp
      tauto
    · rw [signatures,Nat.testBit_or,Bool.or_eq_true]
      exact .inl ((test_bit _ _).mpr rfl)
  · obtain ⟨p,e⟩ := card_eq_one.mp one
    have hp := sub (show p ∈ E by simp [e])
    apply covered (t := m ^^^ bit (pos s p))
    · apply rep
      rw [pixels_one (pos_lt hp),voxel_pos hp,e]
    · rw [signatures,Nat.testBit_or,Bool.or_eq_true]
      refine .inr ((row_iff _ _ _).mpr ⟨_,pos_lt hp,?_⟩)
      rw [if_neg (by simp [away p (by simp [e])]),Nat.testBit_or,Bool.or_eq_true]
      refine .inl ((test_bit _ _).mpr ?_)
      rw [single_eq,single_eq]
      rfl
  · obtain ⟨p,q,ne,e⟩ := card_eq_two.mp two
    have hp := sub (show p ∈ E by simp [e])
    have hq := sub (show q ∈ E by simp [e])
    rcases lt_or_gt_of_ne (mt (pos_inj hp hq) ne) with lt | lt
    · exact both q p hq hp (e.trans (pair_comm p q)) lt
    · exact both p q hp hq e lt

theorem present (vol : x.s.volume < 128)
    (ca : k ≤ paid x.s x.a + 2) (cb : k ≤ paid x.s x.b + 2)
    (dis : (signatures x.s (strip x.s x.a) d &&& signatures x.s (strip x.s x.b) d) = 0)
    (h : Optical x k A B) (contacts : Match 0 (dims x.s) A B) : HasEnd x.s A := by
  by_contra no
  have nb : ¬ HasEnd x.s B := by
    rintro ⟨p,hp,t⟩
    exact no ⟨p,(contacts p t).mpr hp,t⟩
  have ua := h.first
  have ub := h.second
  rw [Entry.A,cost no] at ua
  rw [Entry.B,cost nb] at ub
  obtain ⟨a,ea,ha⟩ := covers (m:=x.a) h.insideP no (by omega) d
  obtain ⟨b,eb,hb⟩ := covers (m:=x.b) h.insideQ nb (by omega) d
  have eq : history x.s a = history x.s b := by
    rw [← beq_iff_eq,← samePower,power_iff vol,ea,eb]
    exact h.same
  rw [eq] at ha
  exact common_bit.mpr ⟨_,ha,hb⟩ dis

end
end Diffraction.Atlas.P25
