import Diffraction.Enumeration.Lane

/-! The packed floods implement exactly the ordinary mask operations
in the atlas checker, simultaneously at every active assignment. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Matrix.Packed
open Manifest Routing Grid

variable {w r a b x y i j : ℕ} {s : Shape} {A B : Routing.Mask Axis}

private theorem flood_step (w : ℕ) (s : Shape) (m n p : ℕ) :
    flood w s m (n+1) p = flood w s m n (next w s m p) := by
  rw [flood]
  split
  · next e =>
    rw [beq_iff_eq] at e
    rw [e]
    cases n with
    | zero => rfl
    | succ k => rw [flood]; simp [e]
  · rfl

private theorem ordinary_step (s : Shape) (m n p : ℕ) :
    Atlas.flood s .face m (n+1) p = Atlas.flood s .face m n (Atlas.visit s .face m p) := by
  rw [Atlas.flood]
  split
  · next e =>
    rw [beq_iff_eq] at e
    rw [e]
    cases n with
    | zero => rfl
    | succ k => rw [Atlas.flood]; simp [e]
  · rfl

theorem Lane.flood (hm : Lane w r a x) (hr : r < w) (s : Shape) (n : ℕ)
    (hp : Lane w r b y) : Lane w r (Packed.flood w s a n b) (Atlas.flood s .face x n y) := by
  induction n generalizing b y with
  | zero => exact hp
  | succ n ih =>
    rw [flood_step,ordinary_step]
    exact ih (hp.bor (hm.band (hp.spread hr s)))

theorem Lane.start (hm : Lane w r a x) (hr : r < w) (s : Shape) :
    Lane w r (Packed.start w s a) (Atlas.live s .face x) :=
  hm.flood hr s _ (hm.band (lane_tile hr Atlas.marks_small))

theorem Lane.paid (hm : Lane w r a x) (hr : r < w) (s : Shape) :
    Lane w r (Packed.paid w s a) (Atlas.layers s .face x 1) :=
  hm.flood hr s _ ((lane_tile hr Atlas.marks_small).bor ((hm.start hr s).spread hr s))

theorem Lane.join (h : Lane w r a x) (n : ℕ) :
    (Packed.join w n a).testBit r = true ↔ ∃ i < n, x.testBit i = true := by
  induction n generalizing a x with
  | zero => simp [Packed.join]
  | succ n ih =>
    have t := h.shr 1
    rw [Nat.mul_one] at t
    have low := h 0
    simp only [Nat.mul_zero,add_zero] at low
    rw [Packed.join,Nat.testBit_or,Bool.or_eq_true,low,ih t]
    constructor
    · rintro (yes|⟨i,hi,e⟩)
      · exact ⟨0,by omega,yes⟩
      · exact ⟨1+i,by omega,by rwa [Nat.testBit_shiftRight] at e⟩
    · rintro ⟨i,hi,e⟩
      cases i with
      | zero => exact .inl e
      | succ i =>
        exact .inr ⟨i,by omega,by rw [Nat.testBit_shiftRight,Nat.add_comm]; exact e⟩

theorem Lane.right (h : Lane w r a x) (hr : r < w) (s : Shape) :
    (Packed.right w s a).testBit r = true ↔ (x &&& Atlas.hiX s) ≠ 0 := by
  have bound : Atlas.hiX s < 2^s.volume := Atlas.marks_small
  rw [Packed.right,(h.band (lane_tile hr bound)).join,Atlas.common_bit]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨_,by rwa [Nat.testBit_and,Bool.and_eq_true] at e⟩
  · rintro ⟨i,ha,hb⟩
    refine ⟨i,?_,by simp [ha,hb]⟩
    by_contra! over
    have eq := Nat.testBit_lt_two_pow (lt_of_lt_of_le bound
      (Nat.pow_le_pow_right (by decide : 0 < 2) over))
    rw [eq] at hb
    contradiction

theorem Lane.cross (h : Lane w r a x) (hr : r < w) (ok : Atlas.graphs s = true) :
    (Packed.cross w s a).testBit r = true ↔ Cross 0 Face (dims s) (pixels s x) := by
  rw [Packed.cross,(h.start hr s).right hr s,← bne_iff_ne]
  exact Atlas.test_iff ok

theorem Lane.repair (h : Lane w r a x) (hr : r < w) (ok : Atlas.graphs s = true) :
    (Packed.repair w s a).testBit r = true ↔ Atlas.Budget s .face (pixels s x) 1 := by
  rw [Packed.repair,(h.paid hr s).right hr s,← bne_iff_ne]
  exact Atlas.can_iff ok

theorem Lane.omit (h : Lane w r a x) (hr : r < w) (i : ℕ) :
    Lane w r (omitCell w a i) (x ^^^ (x &&& Atlas.bit i)) := by
  have unit : Lane w r (ones w) 1 := by
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [ones_bit,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · intro e
      by_contra! ne
      have := Nat.mul_le_mul_left w (Nat.one_le_iff_ne_zero.mpr ne)
      rw [Nat.mul_one] at this
      omega
    · rintro rfl
      simpa using hr
  exact h.bxor (h.band (unit.shl hr i))

theorem pixels_omit {x : ℕ} (_hi : i < s.volume) :
    pixels s (x ^^^ (x &&& Atlas.bit i)) = (pixels s x).erase (voxel s i) := by
  ext p
  rw [Finset.mem_erase,mem_pixels,mem_pixels]
  have aux : p ∈ box (dims s) → (p = voxel s i ↔ i = pos s p) := by
    intro hp
    constructor
    · intro eq
      rw [eq,pos_voxel]
    · intro eq
      rw [eq,voxel_pos hp]
  by_cases hp : p ∈ box (dims s)
  · rw [and_iff_right hp,and_iff_right hp,ne_eq,aux hp,Nat.testBit_xor,Nat.testBit_and,
      Atlas.bit_eq,Nat.testBit_two_pow]
    by_cases e : i = pos s p <;> cases x.testBit (pos s p) <;> simp [e]
  · simp [hp]

theorem intact_pass (ok : Atlas.graphs s = true) (h : Robust 0 (dims s) A B)
    (hr : r < w) (g : Lane w r a (encode s A)) (live : x.testBit r = true)
    (cuts : List ℕ) : (intact w s a x cuts).testBit r = true := by
  induction cuts generalizing x with
  | nil => exact live
  | cons i cuts ih =>
    have ne : x ≠ 0 := by intro e; simp [e] at live
    rw [intact,if_neg (by simpa using ne : ¬(x == 0) = true)]
    split
    · next hi =>
      apply ih
      rw [Nat.testBit_and,live,Bool.true_and,(g.omit hr i).cross hr ok,pixels_omit hi,
        pixels_encode h.insideA]
      exact (Atlas.wire_iff h.positive h.insideA).mp h.wireBound _ (voxel_mem hi)
    · exact ih live

theorem screen_pass (ok : Atlas.graphs s = true) (h : Robust 0 (dims s) A B)
    (hr : r < w) {p q : Image} (ha : Lane w r (pack w p) (encode s A))
    (hb : Lane w r (pack w q) (encode s B)) (live : x.testBit r = true)
    (cuts : List ℕ) : (screen w s p q x cuts).testBit r = true := by
  have positive : Atlas.positive s = true := by
    have p := h.positive 0
    have q := h.positive 1
    have t := h.positive 2
    simp only [Atlas.positive,decide_eq_true_eq,dims,xyz_x,xyz_y,xyz_z] at *
    omega
  have fail : (repair w s (pack w q)).testBit r = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have budget := (hb.repair hr ok).mp e
    rw [pixels_encode h.insideB] at budget
    exact (Nat.not_succ_le_self 1) (h.gapBound.trans
      ((Atlas.budget_gap (r:=.face) positive h.insideB (fun f => f)).mp budget))
  have pass : (x ^^^ (x &&& repair w s (pack w q))).testBit r = true := by simp [live,fail]
  unfold screen
  dsimp only
  split
  · next e => rw [beq_iff_eq.mp e,Nat.zero_testBit] at pass; contradiction
  · apply intact_pass ok h hr ha
    rw [Nat.testBit_and,pass,Bool.true_and,ha.cross hr ok,pixels_encode h.insideA]
    exact h.live

end Diffraction.Enumeration.Matrix.Packed
