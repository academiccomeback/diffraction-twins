import Diffraction.Twelfth.Bridge

/-! A contrasting single detector for an isolated motif. Its unit phases
are rational complex numbers. Scaling the amplitude by a fixed integer
makes every comparison a Gaussian-integer calculation. -/
set_option autoImplicit false
namespace Diffraction.Twelfth.OffGrid
open Enumeration.Manifest Enumeration.Grid Recovery Finset
open scoped Real

abbrev Pair := ℤ × ℤ

def square (z : Pair) := z.1^2 + z.2^2
def prod (x y : Pair) : Pair := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def raise (x : Pair) : ℕ → Pair
  | 0 => (1,0)
  | n+1 => prod (raise x n) x

noncomputable def embed (z : Pair) : ℂ := ⟨z.1,z.2⟩

theorem square_embed (z : Pair) : ‖embed z‖^2 = (square z : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [embed,square,pow_two]

theorem embed_prod (x y : Pair) : embed (prod x y) = embed x * embed y := by
  apply Complex.ext <;> simp [embed,prod,Complex.mul_re,Complex.mul_im]

theorem embed_pow (z : Pair) (n : ℕ) : embed (raise z n) = embed z ^ n := by
  induction n with
  | zero => apply Complex.ext <;> simp [embed,raise]
  | succ n ih => rw [raise,embed_prod,ih,pow_succ]

theorem embed_add (x y : Pair) : embed (x + y) = embed x + embed y := by
  apply Complex.ext <;> simp [embed]

theorem embed_neg (x : Pair) : embed (-x) = -embed x := by
  apply Complex.ext <;> simp [embed]

def xpart : Pair := (1292,1155)
def ypart : Pair := (2115,-92)
def scale : ℤ := 1733^5 * 2117^8

noncomputable def xroot : ℂ := embed xpart / 1733
noncomputable def yroot : ℂ := embed ypart / 2117
noncomputable def ray : Frequency Axis :=
  ![xroot.arg/(2*π), yroot.arg/(2*π), 0]

theorem roots : ‖xroot‖ = 1 ∧ ‖yroot‖ = 1 := by
  have hx : square xpart = 1733^2 := by decide
  have hy : square ypart = 2117^2 := by decide
  have a := square_embed xpart
  have b := square_embed ypart
  rw [hx] at a
  rw [hy] at b
  norm_num at a b
  have u : ‖embed xpart‖ = 1733 := by nlinarith [norm_nonneg (embed xpart)]
  have v : ‖embed ypart‖ = 2117 := by nlinarith [norm_nonneg (embed ypart)]
  norm_num [xroot,yroot,norm_div,u,v]

theorem phase (i : ℕ) :
    phasor ray (voxel frame i) = xroot^(i%6) * yroot^(i/6%9) := by
  have ex := Complex.norm_mul_exp_arg_mul_I xroot
  have ey := Complex.norm_mul_exp_arg_mul_I yroot
  rw [roots.1,Complex.ofReal_one,one_mul] at ex
  rw [roots.2,Complex.ofReal_one,one_mul] at ey
  rw [phasor,Fin.sum_univ_three,show ray 2 = 0 by rfl]
  simp only [ray,voxel,frame,Matrix.cons_val_zero,Matrix.cons_val_one,
    xyz_x,xyz_y,Complex.ofReal_zero,zero_mul,add_zero,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,Int.cast_natCast]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show 2*(π:ℂ)*Complex.I*(↑xroot.arg / (2*π) * ↑(i%6) +
      ↑yroot.arg / (2*π) * ↑(i/6%9)) =
      ↑(i%6)*(↑xroot.arg * Complex.I) + ↑(i/6%9)*(↑yroot.arg * Complex.I)
      by field_simp,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_nat_mul,ex,ey]

def integralPower (z : Pair) (d : ℤ) (k n : ℕ) :=
  prod (d^(k-n),0) (raise z n)

theorem integralPower_correct (z : Pair) {d : ℤ} (hd : d ≠ 0) {k n : ℕ} (h : n ≤ k) :
    embed (integralPower z d k n) = (d:ℂ)^k * (embed z/d)^n := by
  rw [integralPower,embed_prod,embed_pow,div_pow]
  have m : embed (d^(k-n),0) = (d:ℂ)^(k-n) := by
    apply Complex.ext <;> simp [embed,← Int.cast_pow]
  rw [m,pow_sub₀ _ (by exact_mod_cast hd) h]
  ring

def ph (i : ℕ) :=
  prod (integralPower xpart 1733 5 (i%6)) (integralPower ypart 2117 8 (i/6%9))

theorem ph_correct (i : ℕ) :
    embed (ph i) = (scale:ℂ) * phasor ray (voxel frame i) := by
  rw [ph,embed_prod,integralPower_correct _ (by decide) (by omega),
    integralPower_correct _ (by decide) (by omega),phase]
  norm_num [xroot,yroot,scale]
  ring

def subtotal (m : ℕ) : Pair :=
  ∑ i ∈ (range frame.volume).filter (fun i => m.testBit i = true), ph i

theorem embed_sum (s : Finset ℕ) :
    embed (∑ i ∈ s, ph i) = ∑ i ∈ s, embed (ph i) := by
  induction s using Finset.induction_on with
  | empty => apply Complex.ext <;> simp [embed]
  | insert a t h ih => rw [sum_insert h,sum_insert h,embed_add,ih]

theorem subtotal_correct (m : ℕ) :
    (scale:ℂ) * evaluate ray (sites (pixels frame m)) = embed (subtotal m) := by
  rw [evaluate_sites,pixels,sum_image (Levels.voxel_injective frame).injOn,mul_sum,
    subtotal,embed_sum]
  simp only [bit_iff,ph_correct]

def patch (p : Pair) (m i : ℕ) : Pair :=
  p + if m.testBit i then -ph i else ph i

theorem patch_correct (m i : ℕ) (hi : i < frame.volume) :
    (scale:ℂ) * evaluate ray (toggle (sites (pixels frame m)) (voxel frame i)) =
    embed (patch (subtotal m) m i) := by
  rw [patch,embed_add,toggle,map_add,mul_add,subtotal_correct,evaluate_single]
  simp only [editSign,sites_coeff]
  by_cases h : m.testBit i = true
  · rw [if_pos ((voxel_pixels hi).mpr h),if_pos h,embed_neg,ph_correct]
    norm_num
  rw [if_neg (mt (voxel_pixels hi).mp h),if_neg h,ph_correct]
  simp

def first : Pair :=
  (-7546312985293521825443159524633881042463371,63998767814129164371234937846267194470653680)
def second : Pair :=
  (1607483639378946603093459654803045370352629,64422085636433362074961851677880414503925120)

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem bases : subtotal pa = first ∧ subtotal pb = second := by decide +kernel

def sensor (t : ℕ) :=
  if t = 0 then first else if t ≤ 54 then patch first pa (t-1) else patch second pb (t-55)

theorem sensor_correct {t : ℕ} (ht : t < 109) :
    (scale:ℂ) * evaluate ray (label t) = embed (sensor t) := by
  unfold sensor label
  split
  · rw [subtotal_correct,bases.1]
  split
  · rw [patch_correct _ _ (by change t-1 < 54; omega),bases.1]
  rw [patch_correct _ _ (by change t-55 < 54; omega),bases.2]

noncomputable def sample (t : ℕ) := power (label t) ray
def out (t : ℕ) := square (sensor t)

theorem measured {t : ℕ} (ht : t < 109) :
    (scale:ℝ)^2 * sample t = out t := by
  have h := congrArg (fun z : ℂ => ‖z‖^2) (sensor_correct ht)
  rw [out,← square_embed,← show ‖(scale:ℂ) * evaluate ray (label t)‖^2 =
    ‖embed (sensor t)‖^2 from h,norm_mul,mul_pow,Complex.norm_intCast]
  simp [sample,power]

def minSep : ℤ := |out 63 - out 52|
noncomputable def margin := (minSep:ℝ)/(scale:ℝ)^2

def checked (i : ℕ) : Bool := (List.range i).all fun j => decide (minSep ≤ |out i - out j|)

theorem audited : (List.range 109).all checked = true := by decide +kernel

theorem scale_positive : 0 < (scale:ℝ)^2 := by
  unfold scale
  positivity

theorem margin_range : (6363:ℝ)/100000 < margin ∧ margin < (6364:ℝ)/100000 := by
  have h : 6363*scale^2 < 100000*minSep ∧ 100000*minSep < 6364*scale^2 :=
    by decide +kernel
  have a : (6363:ℝ) * (scale:ℝ)^2 < 100000*minSep := by exact_mod_cast h.1
  have b : (100000:ℝ)*minSep < 6364*(scale:ℝ)^2 := by exact_mod_cast h.2
  rw [margin,div_lt_div_iff₀ (by norm_num) scale_positive,
    div_lt_div_iff₀ scale_positive (by norm_num)]
  constructor <;> linarith

theorem separation {i j : ℕ} (hi : i < 109) (hj : j < 109) (ne : i ≠ j) :
    margin ≤ |sample i - sample j| := by
  have ordered : ∀ a < 109, ∀ b < a, minSep ≤ |out a - out b| := by
    intro a ha b hb
    have e := List.all_eq_true.mp audited a (List.mem_range.mpr ha)
    exact of_decide_eq_true (List.all_eq_true.mp e b (List.mem_range.mpr hb))
  have comp : minSep ≤ |out i - out j| := by
    rcases lt_or_gt_of_ne ne with h|h
    · rw [abs_sub_comm]
      exact ordered j hj i h
    exact ordered i hi j h
  rw [margin,div_le_iff₀ scale_positive,mul_comm,← abs_of_pos scale_positive,
    ← abs_mul,mul_sub,measured hi,measured hj]
  exact_mod_cast comp

theorem attained : |sample 63 - sample 52| = margin := by
  rw [margin,eq_div_iff scale_positive.ne',mul_comm,← abs_of_pos scale_positive,
    ← abs_mul,mul_sub,measured (by decide : 63 < 109),measured (by decide : 52 < 109)]
  simp [minSep]

theorem unique {i j : ℕ} (hi : i < 109) (hj : j < 109) (z : ℝ)
    (a : |sample i - z| < margin / 2) (b : |sample j - z| < margin / 2) : i = j := by
  by_contra ne
  have h := (separation hi hj ne).trans (abs_sub_le _ z _)
  rw [abs_sub_comm z] at h
  linarith only [h,a,b]

theorem positive : 0 < margin := lt_trans (by norm_num) margin_range.1

theorem outside (c : ℕ) : ray ≠ frequency c := by
  intro h
  obtain ⟨i,hi,j,hj,ne,eq⟩ := single_insufficient c
  have u := separation (by omega : i+1 < 109) (by omega : j+1 < 109) (by omega)
  have he : sample (i+1) = sample (j+1) := by simpa only [sample,h,reading] using eq
  rw [he,sub_self,abs_zero] at u
  exact positive.not_ge u

theorem minimum (z : ℝ) :
    ∃ i ∈ range 109, ∀ j ∈ range 109, |sample i - z| ≤ |sample j - z| :=
  exists_min_image _ _ ⟨0,mem_range.mpr (by decide)⟩

noncomputable def decode (z : ℝ) : ℕ := Classical.choose (minimum z)

theorem recover {i : ℕ} (hi : i < 109) {z : ℝ} (a : |sample i - z| < margin / 2) :
    decode z = i := by
  obtain ⟨hu,hv⟩ := Classical.choose_spec (minimum z)
  exact unique (mem_range.mp hu) hi z ((hv i (mem_range.mpr hi)).trans_lt a) a

theorem clean (b : Bool) {z : ℝ}
    (h : |power (sites (pixels frame (side b))) ray - z| < margin / 2) :
    unpack (decode z) = none := by
  have e : power (sites (pixels frame pa)) ray = power (sites (pixels frame pb)) ray :=
    sites_power_iff.mpr Atlas.area54.1.same ray
  have a : |sample 0 - z| < margin / 2 := by
    cases b
    · exact h
    change |power (sites (pixels frame pa)) ray - z| < margin / 2
    rw [e]
    exact h
  rw [recover (by decide : 0 < 109) a]
  rfl

theorem changed (b : Bool) {x : Routing.Point Axis} (hx : x ∈ Routing.box (dims frame))
    {z : ℝ} (h : |power (toggle (sites (pixels frame (side b))) x) ray - z| < margin / 2) :
    unpack (decode z) = some (b,x) := by
  obtain ⟨ht,hu,he⟩ := ticket_spec b hx
  rw [← he] at h
  rw [recover ht h,hu]

theorem sharp (f : ℝ → ℕ) :
    ∃ i < 109, ∃ z, |sample i - z| = margin / 2 ∧ f z ≠ i := by
  let z := (sample 63 + sample 52)/2
  have a : |sample 63 - z| = margin / 2 := by
    rw [show sample 63 - z = (sample 63 - sample 52)/2 by dsimp [z];ring, abs_div, attained]
    norm_num
  have b : |sample 52 - z| = margin / 2 := by
    rw [show sample 52 - z = -(sample 63 - z) by dsimp [z];ring,abs_neg,a]
  by_cases h : f z = 52
  · exact ⟨63,by decide,z,a,by omega⟩
  exact ⟨52,by decide,z,b,h⟩

end Diffraction.Twelfth.OffGrid
