import Diffraction.PanelGaps
import Diffraction.Atlas.TwoSets

/-! Six fixed detectors on the finite 3 by 3 panel. Two tenth-step
readings supplement the axes and diagonals of the twelfth-step grid.
The normalization divides the squared field by 9^2 at all six points. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Twelfth.Tenths
open Enumeration.Manifest Enumeration.Grid Recovery Finset AddMonoidAlgebra Copies
open scoped Real ComplexConjugate

variable {r s : Index} {x : Site Axis} {b a : Bool} {u v : Patch}

def along (r : Index) (d : Bool) := if d then r.2 else r.1

theorem along_shift (r : Index) (d : Bool) : shift r (axis d) = 12 * along r d := by
  cases d <;> rfl

theorem along_box (hr : r ∈ nine) (d : Bool) :
    0 ≤ along r d ∧ along r d < 3 := by
  obtain ⟨u,v⟩ := mem_product.mp hr
  obtain ⟨i,hi,ei⟩ := mem_image.mp u
  obtain ⟨j,hj,ej⟩ := mem_image.mp v
  rw [mem_range] at hi hj
  cases d <;> simp [along] <;> omega

theorem unit_sign (b : Bool) (x : Site Axis) : |editSign (motif b) x| = 1 := by
  rcases sites_binary (pixels frame (side b)) x with e|e <;> norm_num [editSign,motif,e]

theorem value_at (b d : Bool) (hr : r ∈ nine) (hx : x ∈ Routing.box (dims frame)) :
    power (toggle (pattern nine b) (shift r+x)) (ray d) =
      power (pattern nine b) (ray d) + 1 +
        editSign (motif b) x * val (slot b d (x (axis d)) (along r d)) / 2 := by
  have he : editSign (pattern nine b) (shift r+x) = editSign (motif b) x := by
    simp only [editSign,occupied b hr hx]
  have hp : ‖phasor (ray d) (shift r+x)‖ = 1 := by
    simp [phasor,Fin.sum_univ_three,Complex.norm_exp]
  have ht : ‖(editSign (motif b) x:ℂ) * phasor (ray d) (shift r+x)‖^2 = 1 := by
    rw [norm_mul,hp,Complex.norm_real,Real.norm_eq_abs,unit_sign,one_mul,one_pow]
  have h := projection_sum b d (shift r+x)
  rw [Pi.add_apply,along_shift,entry_correct] at h
  rw [power,toggle,map_add,evaluate_single,he,add_comm,Complex.sq_norm,Complex.normSq_add,
    Complex.normSq_eq_norm_sq,ht,Complex.normSq_eq_norm_sq,mul_assoc,
    Complex.re_ofReal_mul,slot,← h,power]
  ring

def discrepancy (p q : Recovery.Mask Axis) (k : Frequency Axis) :=
  |power p k - power q k| / 81

theorem distinct_copy (b : Bool) (hr : r ∈ nine) (hs : s ∈ nine)
    (hx : x ∈ Routing.box (dims frame)) (d : Bool) (ne : along r d ≠ along s d) :
    1/9 ≤ discrepancy (toggle (pattern nine b) (shift r+x))
      (toggle (pattern nine b) (shift s+x)) (ray d) := by
  have h : 0 ≤ x (axis d) ∧ x (axis d) < if d then 9 else 6 := by
    rw [coords] at hx
    cases d
    · exact hx.1
    exact hx.2.1
  have gap := slot_separation b d h.1 h.2 (along_box hr d) (along_box hs d) ne
  rw [discrepancy,value_at b d hr hx,value_at b d hs hx,add_sub_add_left_eq_sub,
    ← sub_div,← mul_sub,abs_div,abs_mul,unit_sign,one_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [gap]

def orders (p q : Recovery.Mask Axis) :=
  max (max (discrepancy p q (frequency 1)) (discrepancy p q (frequency 12)))
      (max (discrepancy p q (frequency 13)) (discrepancy p q (frequency 133)))

def extra (p q : Recovery.Mask Axis) :=
  max (discrepancy p q (ray false)) (discrepancy p q (ray true))

def six (p q : Recovery.Mask Axis) := max (orders p q) (extra p q)

theorem count : #nine = 9 := by decide +kernel

theorem orders_exact (b a : Bool) (hu : allowed nine u) (hv : allowed nine v) :
    orders (signal nine b u) (signal nine a v) = four 9 (localCode b u) (localCode a v) := by
  have h (c : ℕ) : discrepancy (signal nine b u) (signal nine a v) (frequency c) =
      |scaled 9 c (localCode b u) - scaled 9 c (localCode a v)| := by
    rw [discrepancy,order_eq b hu,order_eq a hv,count,scaled,scaled,← sub_div,abs_div]
    norm_num
  rw [orders,four,two,two,h,h,h,h]

theorem unique_repeat (hu : allowed nine u) (hv : allowed nine v)
    (h : localCode b u = localCode a v) (ne : result b u ≠ result a v) :
    1/9 ≤ extra (signal nine b u) (signal nine a v) := by
  have e := congrArg unpack h
  rcases u with _|⟨r,x⟩ <;> rcases v with _|⟨s,y⟩
  · exact (ne rfl).elim
  · change s ∈ nine ∧ y ∈ Routing.box (dims frame) at hv
    rw [localCode,localCode,(ticket_spec a hv.2).2.1] at e
    contradiction
  · change r ∈ nine ∧ x ∈ Routing.box (dims frame) at hu
    rw [localCode,localCode,(ticket_spec b hu.2).2.1] at e
    contradiction
  change r ∈ nine ∧ x ∈ Routing.box (dims frame) at hu
  change s ∈ nine ∧ y ∈ Routing.box (dims frame) at hv
  rw [localCode,localCode,(ticket_spec b hu.2).2.1,(ticket_spec a hv.2).2.1] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
  by_cases d : r.1 = s.1
  · apply le_max_of_le_right
    exact distinct_copy b hu.1 hv.1 hu.2 true (fun f => ne (by rw [Prod.ext d f]))
  apply le_max_of_le_left
  exact distinct_copy b hu.1 hv.1 hu.2 false d

theorem separation (hu : allowed nine u) (hv : allowed nine v) (ne : result b u ≠ result a v) :
    Four.margin / 9 ≤ six (signal nine b u) (signal nine a v) := by
  by_cases h : localCode b u = localCode a v
  · refine le_max_of_le_right (le_trans ?_ (unique_repeat hu hv h ne))
    unfold Four.margin
    have a : √3 < 2 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num
    linarith
  apply le_max_of_le_left
  rw [orders_exact b a hu hv]
  exact (margins (by norm_num : (1:ℝ) ≤ 9) (code_bound b hu) (code_bound a hv) h).2

def first : Patch := some ((1,0),xyz 2 2 0)
def second : Patch := some ((1,0),xyz 3 2 0)

theorem placements : allowed nine first ∧ allowed nine second := by
  have r : ((1,0) : Index) ∈ nine := by decide +kernel
  exact ⟨⟨r,by rw [coords];decide⟩,⟨r,by rw [coords];decide⟩⟩

theorem witness_extra :
    extra (signal nine false first) (signal nine false second) = 3/81 := by
  have r : ((1,0) : Index) ∈ nine := by decide +kernel
  have p : xyz 2 2 0 ∈ Routing.box (dims frame) := by rw [coords];decide
  have q : xyz 3 2 0 ∈ Routing.box (dims frame) := by rw [coords];decide
  have occ : xyz 2 2 0 ∈ pixels frame (side false) ∧
      xyz 3 2 0 ∈ pixels frame (side false) := by
    rw [mem_pixels,mem_pixels,coords,coords]
    decide
  have sx : editSign (motif false) (xyz 2 2 0) = -1 := by
    norm_num [editSign,motif,sites_coeff,occ.1]
  have sy : editSign (motif false) (xyz 3 2 0) = -1 := by
    norm_num [editSign,motif,sites_coeff,occ.2]
  have a : slot false false 2 1 = (138,54) := by decide +kernel
  have c : slot false false 3 1 = (132,54) := by decide +kernel
  rw [extra,first,second,signal,signal,discrepancy,discrepancy,
    value_at false false r p,value_at false false r q,
    value_at false true r p,value_at false true r q,sx,sy]
  simp only [along,axis,Bool.false_eq_true,↓reduceIte,xyz_x,xyz_y,a,c,sub_self,abs_zero,
    zero_div,add_sub_add_left_eq_sub]
  have eq : -1 * val (138,54) / 2 - -1 * val (132,54) / 2 = -3 := by
    norm_num [val]
    ring
  rw [eq]
  norm_num

theorem attained : result false first ≠ result false second ∧
    six (signal nine false first) (signal nine false second) = Four.margin / 9 := by
  have e : localCode false first = 15 ∧ localCode false second = 16 := by decide +kernel
  constructor
  · intro h
    have g := congrArg (fun a : Option (Bool × Index × Site Axis) =>
        a.map (fun v => v.2.2 0)) h
    have h' : some (2:ℤ) = some 3 := g
    contradiction
  rw [six,orders_exact false false placements.1 placements.2,e.1,e.2,
    (sharp (by norm_num : (1:ℝ) ≤ 9)).2,witness_extra,max_eq_left]
  have h : 1.7 < √3 := by rw [Real.lt_sqrt (by norm_num)];norm_num
  unfold Four.margin
  linarith

/-- Clean is a single label. Every other answer specifies the base,
the copy containing the fault and the site in that copy. -/
def answers : Finset (Option (Bool × Index × Site Axis)) :=
  insert none (((univ : Finset Bool) ×ˢ (nine ×ˢ Routing.box (dims frame))).image some)

theorem all_answers (z : Option (Bool × Index × Site Axis)) :
    z ∈ answers ↔ ∃ (b : Bool) (p : Patch), allowed nine p ∧ z = result b p := by
  constructor
  · intro h
    rcases mem_insert.mp h with rfl|g
    · exact ⟨false,none,trivial,rfl⟩
    obtain ⟨⟨b,r,x⟩,h',rfl⟩ := mem_image.mp g
    exact ⟨b,some (r,x),mem_product.mp (mem_product.mp h').2,rfl⟩
  rintro ⟨b,(_|⟨r,x⟩),h,rfl⟩
  · exact mem_insert_self _ _
  change r ∈ nine ∧ x ∈ Routing.box (dims frame) at h
  exact mem_insert_of_mem (mem_image.mpr
    ⟨(b,r,x),mem_product.mpr ⟨mem_univ _,mem_product.mpr h⟩,rfl⟩)

theorem answer_count : #answers = 973 := by
  rw [answers,card_insert_of_notMem (by simp),card_image_of_injective _ (fun _ _ h => Option.some.inj h),
    card_product,card_product,count,Atlas.box_size]
  decide

def sensors : List (Frequency Axis) :=
  [frequency 1,frequency 12,frequency 13,frequency 133,ray false,ray true]

def level (p : Recovery.Mask Axis) (k : Frequency Axis) := power p k / 81

theorem discrepancy_level (p q : Recovery.Mask Axis) (k : Frequency Axis) :
    discrepancy p q k = |level p k - level q k| := by
  rw [discrepancy,level,level,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<81)]

theorem six_lt {p q : Recovery.Mask Axis} {e : ℝ} :
    six p q < e ↔ ∀ k ∈ sensors, |level p k - level q k| < e := by
  simp only [six,orders,extra,max_lt_iff,discrepancy_level,sensors,List.mem_cons,
    List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  tauto

theorem six_le {p q : Recovery.Mask Axis} {e : ℝ} :
    six p q ≤ e ↔ ∀ k ∈ sensors, |level p k - level q k| ≤ e := by
  simp only [six,orders,extra,max_le_iff,discrepancy_level,sensors,List.mem_cons,
    List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  tauto

theorem tolerance (hu : allowed nine u) (hv : allowed nine v) (z : Frequency Axis → ℝ)
    (h : ∀ k ∈ sensors, |level (signal nine b u) k - z k| < Four.margin / 18)
    (g : ∀ k ∈ sensors, |level (signal nine a v) k - z k| < Four.margin / 18) :
    result b u = result a v := by
  by_contra ne
  apply not_lt.mpr (separation hu hv ne)
  apply six_lt.mpr
  intro k hk
  have hi := h k hk
  have hj := g k hk
  rw [abs_sub_comm] at hj
  exact (abs_sub_le _ (z k) _).trans_lt (by linarith only [hi,hj])

theorem tie :
    ∃ z : Frequency Axis → ℝ, ∀ k ∈ sensors,
      |level (signal nine false first) k - z k| ≤ Four.margin / 18 ∧
      |level (signal nine false second) k - z k| ≤ Four.margin / 18 := by
  refine ⟨fun k => (level (signal nine false first) k +
    level (signal nine false second) k)/2,?_⟩
  intro k hk
  have h := six_le.mp attained.2.le k hk
  simp only [abs_le] at h ⊢
  constructor <;> constructor <;> linarith only [h.1,h.2]

theorem panel_angle {c d : ℕ} (hc : 0 < c) (hd : 0 < d) {m : ℤ} (hm : 0 < m) (j : ℤ) :
    resolves (panel c d) (Cone.point (panelBox c d) m j) := by
  have hs : (panel c d).Nonempty :=
    ⟨(0,0),mem_product.mpr ⟨mem_image.mpr ⟨0,mem_range.mpr hc,by simp⟩,
      mem_image.mpr ⟨0,mem_range.mpr hd,by simp⟩⟩⟩
  have hw : ∀ i, 0 < panelBox c d i := by
    intro k
    rcases Enumeration.Grid.axes k with rfl|rfl|rfl <;> simp [panelBox,hc,hd]
  exact Copies.solves hs hw rfl (Copies.panel_fits c d) hm j

/-- A separate exact, single-point design, with no numerical precision
claim. The two planar components are approximately 0.001158 and 0.082233. -/
theorem one_reading : resolves (panel 3 3) (Cone.point (panelBox 3 3) 25 6) :=
  panel_angle (by decide : 0 < 3) (by decide : 0 < 3) (by decide : (0:ℤ)<25) 6

end Diffraction.Twelfth.Tenths
