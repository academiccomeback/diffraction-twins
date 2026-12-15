import Diffraction.Twelfth.Bridge
import Diffraction.FourSamples

/-! A single fault in a finite array. The period is twelve cells on each
axis. At the exact reciprocal lattice points a copy has unit translation
phase. Its index disappears, even if every order is retained. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Twelfth.Copies
open Enumeration.Manifest Enumeration.Grid Recovery Finset AddMonoidAlgebra
open scoped Real

abbrev Index := ℤ × ℤ

def shift (r : Index) : Site Axis := xyz (12*r.1) (12*r.2) 0

def motif (b : Bool) := sites (pixels frame (side b))

def pattern (S : Finset Index) (b : Bool) : Recovery.Mask Axis :=
  ∑ r ∈ S, single (shift r) 1 * motif b

variable {S : Finset Index} {r s : Index} {x y : Site Axis}

theorem disjoint_boxes (hx : x ∈ Routing.box (dims frame))
    (hy : y ∈ Routing.box (dims frame)) (e : shift r + x = shift s + y) : r = s := by
  have h₁ := congrFun e 0
  have h₂ := congrFun e 1
  rw [coords] at hx hy
  simp only [frame,Nat.cast_ofNat] at hx hy
  simp only [Pi.add_apply,shift,xyz_x,xyz_y] at h₁ h₂
  exact Prod.ext (by omega) (by omega)

theorem occupied (b : Bool) (hr : r ∈ S) (hx : x ∈ Routing.box (dims frame)) :
    (pattern S b).coeff (shift r + x) = (motif b).coeff x := by
  rw [pattern,coeff_sum,Finsupp.finsetSum_apply,sum_eq_single_of_mem r hr]
  · rw [coeff_single_mul_apply,one_mul,neg_add_cancel_left]
  intro s _ ne
  rw [coeff_single_mul_apply,one_mul,motif,sites_coeff,if_neg]
  intro z
  apply ne
  exact disjoint_boxes (mem_pixels.mp z).1 hx (add_neg_cancel_left _ _)

theorem binary (S : Finset Index) (b : Bool) : Binary (pattern S b) := by
  intro z
  by_cases h : ∃ r ∈ S, ∃ x ∈ Routing.box (dims frame), z = shift r + x
  · obtain ⟨r,hr,x,hx,rfl⟩ := h
    rw [occupied b hr hx]
    exact sites_binary _ _
  left
  rw [pattern,coeff_sum,Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro r hr
  rw [coeff_single_mul_apply,one_mul,motif,sites_coeff,if_neg]
  intro u
  exact h ⟨r,hr,_,(mem_pixels.mp u).1,(add_neg_cancel_left _ _).symm⟩

theorem phase (c : ℕ) (r : Index) : phasor (frequency c) (shift r) = 1 := by
  have arg : (∑ i, (frequency c i : ℂ) * (shift r i : ℂ)) =
      ((↑(c%12)*r.1 + ↑(c/12)*r.2 : ℤ) : ℂ) := by
    simp only [Fin.sum_univ_three,frequency,Matrix.cons_val_zero,Matrix.cons_val_one,
      shift,xyz_x,xyz_y,xyz_z]
    generalize c % 12 = p
    generalize c / 12 = q
    push_cast
    ring
  rw [phasor,arg,mul_comm,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]

theorem clean_field (S : Finset Index) (b : Bool) (c : ℕ) :
    evaluate (frequency c) (pattern S b) = (#S:ℂ) * evaluate (frequency c) (motif b) := by
  simp [pattern,map_sum,evaluate_single,phase,nsmul_eq_mul]

theorem edited_field (b : Bool) (hr : r ∈ S) (hx : x ∈ Routing.box (dims frame)) (c : ℕ) :
    evaluate (frequency c) (toggle (pattern S b) (shift r + x)) =
    (#S:ℂ) * evaluate (frequency c) (motif b) +
      (editSign (motif b) x : ℂ) * phasor (frequency c) x := by
  rw [toggle,map_add,clean_field,evaluate_single,phasor_add,phase,one_mul]
  simp only [editSign,occupied b hr hx]

/-- Identical amplitudes at all orders, despite distinct binary masks. -/
theorem cannot_locate (b : Bool) (hr : r ∈ S) (hs : s ∈ S) (ne : r ≠ s)
    (hx : x ∈ Routing.box (dims frame)) :
    toggle (pattern S b) (shift r + x) ≠ toggle (pattern S b) (shift s + x) ∧
    ∀ c, evaluate (frequency c) (toggle (pattern S b) (shift r + x)) =
         evaluate (frequency c) (toggle (pattern S b) (shift s + x)) := by
  constructor
  · intro h
    have neq : shift r + x ≠ shift s + x := fun he => ne (disjoint_boxes hx hx he)
    have hc := congrArg (fun a : Recovery.Mask Axis => a.coeff (shift r + x)) h
    rw [toggle_at,toggle_away _ neq] at hc
    rcases binary S b (shift r + x) with e|e <;> linarith
  intro c
  rw [edited_field b hr hx,edited_field b hs hx]

theorem edit_unit (b : Bool) (x : Site Axis) (k : Frequency Axis) :
    ‖(editSign (motif b) x : ℂ) * phasor k x‖^2 = 1 := by
  have h : ‖phasor k x‖ = 1 := by
    simp [phasor,Fin.sum_univ_three,Complex.norm_exp]
  rw [norm_mul,h,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,editSign]
  rcases sites_binary (pixels frame (side b)) x with e|e <;> norm_num [motif,e]

theorem interference (n : ℝ) (z u : ℂ) (hu : ‖u‖^2 = 1) :
    ‖(n:ℂ) * z + u‖^2 = n^2 * ‖z‖^2 + n * (‖z + u‖^2 - ‖z‖^2 - 1) + 1 := by
  rw [Complex.sq_norm,Complex.normSq_apply] at hu
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  linear_combination (1-n) * hu

theorem clean_power (b : Bool) (c : ℕ) : power (motif b) (frequency c) = reading c 0 := by
  cases b
  · rfl
  exact (sites_power_iff.mpr Atlas.area54.1.same (frequency c)).symm

/-- The extra one is the defect's own power. It is shared by all edits. -/
def rawOrder (n : ℝ) (c t : ℕ) :=
  n^2 * reading c 0 + if t = 0 then 0 else n * (reading c t - reading c 0 - 1) + 1

theorem clean_array (S : Finset Index) (b : Bool) (c : ℕ) :
    power (pattern S b) (frequency c) = rawOrder #S c 0 := by
  rw [power,clean_field,norm_mul,mul_pow,rawOrder,if_pos rfl,add_zero,← clean_power b]
  simp [power]

theorem single_fault (b : Bool) (hr : r ∈ S) (hx : x ∈ Routing.box (dims frame)) (c : ℕ) :
    power (toggle (pattern S b) (shift r + x)) (frequency c) =
      rawOrder #S c (ticket b x) := by
  have hn : ticket b x ≠ 0 := by unfold ticket;split <;> omega
  rw [power,edited_field b hr hx,← Complex.ofReal_natCast,interference _ _ _ (edit_unit b x _),
    rawOrder,if_neg hn,← clean_power b,reading,(ticket_spec b hx).2.2]
  simp only [power,toggle,map_add,evaluate_single,motif]
  ring


/-! Divide the ideal single-point power by the square of the number of
coherently illuminated copies. This fixes the clean order powers as the
array size varies. It is a normalization, not a photon collection law. -/
def scaled (n : ℝ) (c t : ℕ) := rawOrder n c t / n^2

def two (n : ℝ) (c d i j : ℕ) :=
  max |scaled n c i - scaled n c j| |scaled n d i - scaled n d j|

def four (n : ℝ) (i j : ℕ) := max (two n 1 12 i j) (two n 13 133 i j)

variable {i j : ℕ} {n : ℝ}

theorem difference (hn : 0 < n) (c : ℕ) (hi : i ≠ 0) (hj : j ≠ 0) :
    scaled n c i - scaled n c j = (reading c i - reading c j) / n := by
  simp only [scaled,rawOrder,if_neg hi,if_neg hj]
  field_simp
  ring

theorem two_edits (hn : 0 < n) (c d : ℕ) (hi : i ≠ 0) (hj : j ≠ 0) :
    two n c d i j = distance c d i j / n := by
  rw [two,difference hn c hi hj,difference hn d hi hj,abs_div,abs_div,
    abs_of_pos hn,distance,← max_div_div_right hn.le]

theorem four_edits (hn : 0 < n) (hi : i ≠ 0) (hj : j ≠ 0) :
    four n i j = Four.dist4 i j / n := by
  rw [four,two_edits hn _ _ hi hj,two_edits hn _ _ hi hj,
    Four.dist4,← max_div_div_right hn.le]

theorem horizontal_test : (List.range 109).all (fun i => decide (i = 0) ||
    nonnegative (horizontal i-horizontal 0-(7,0)) ||
    nonnegative (horizontal 0-horizontal i-(7,0))) = true := by decide +kernel

theorem strong (hi : i < 109) (ni : i ≠ 0) : 7 ≤ |reading 1 i - reading 1 0| := by
  have h := List.all_eq_true.mp horizontal_test i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true,decide_eq_true_eq,ni,false_or] at h
  rw [horizontal_exact hi,horizontal_exact (by decide : 0 < 109)]
  have v : value (7,0) = 7 := by norm_num [value]
  rcases h with h|h
  · have hp := nonnegative_sound h
    rw [value_sub,value_sub,v,sub_nonneg] at hp
    exact hp.trans (le_abs_self _)
  have hp := nonnegative_sound h
  rw [value_sub,value_sub,v,sub_nonneg] at hp
  rw [abs_sub_comm]
  exact hp.trans (le_abs_self _)

theorem clean_separation (hn : 1 ≤ n) (hi : i < 109) (ni : i ≠ 0) :
    6 / n ≤ two n 1 12 i 0 := by
  have pos : 0 < n := by linarith
  have eq : scaled n 1 i - scaled n 1 0 =
      (reading 1 i - reading 1 0 - 1 + 1/n) / n := by
    rw [scaled,scaled,rawOrder,rawOrder,if_neg ni,if_pos rfl]
    field_simp
    ring
  apply le_max_of_le_left
  rw [eq,abs_div,abs_of_pos pos]
  apply div_le_div_of_nonneg_right _ pos.le
  have hl : 0 < 1/n := by positivity
  have hh : 1/n ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  rcases le_abs.mp (strong hi ni) with h|h
  · exact le_abs.mpr (.inl (by linarith))
  exact le_abs.mpr (.inr (by linarith))

theorem reversed (n : ℝ) (c d i j : ℕ) : two n c d i j = two n c d j i := by
  rw [two,two,abs_sub_comm (scaled n c i),abs_sub_comm (scaled n d i)]

theorem margins (hn : 1 ≤ n) (hi : i < 109) (hj : j < 109) (ne : i ≠ j) :
    gap / n ≤ two n 1 12 i j ∧ Four.margin / n ≤ four n i j := by
  have h : 0 < n := by linarith
  have clean : i = 0 ∨ j = 0 →
      gap / n ≤ two n 1 12 i j ∧ Four.margin / n ≤ four n i j := by
    intro e
    have ha : 6 / n ≤ two n 1 12 i j := by
      rcases e with e|e
      · subst i
        rw [reversed]
        exact clean_separation hn hj ne.symm
      subst j
      exact clean_separation hn hi ne
    have lo : gap ≤ 6 := by linarith only [gap_range.2]
    have hi' : Four.margin ≤ 6 := by
      unfold Four.margin
      have a : √3 < 2 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num
      linarith
    exact ⟨(div_le_div_of_nonneg_right lo h.le).trans ha,
      le_max_of_le_left ((div_le_div_of_nonneg_right hi' h.le).trans ha)⟩
  by_cases e : i = 0 ∨ j = 0
  · exact clean e
  obtain ⟨ni,nj⟩ := not_or.mp e
  rw [two_edits h _ _ ni nj,four_edits h ni nj]
  exact ⟨div_le_div_of_nonneg_right (separated hi hj ne) h.le,
    div_le_div_of_nonneg_right (Four.separation hi hj ne) h.le⟩

theorem sharp (hn : 1 ≤ n) :
    two n 1 12 15 21 = gap / n ∧ four n 15 16 = Four.margin / n := by
  have h : 0 < n := by linarith
  rw [two_edits h _ _ (by decide) (by decide),four_edits h (by decide) (by decide),
    closest,Four.closest4]
  exact ⟨rfl,rfl⟩

end Diffraction.Twelfth.Copies
