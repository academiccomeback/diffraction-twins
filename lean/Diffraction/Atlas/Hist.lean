import Diffraction.Atlas.Padded

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Exact digit recovery from the product, and equivalence to all lags. -/
variable {s : Shape} {m b j : ℕ} {d : Point Axis}

theorem lag_bound (A : Routing.Mask Axis) (d : Point Axis) : correlation A d ≤ A.card := by
  let f := fun e : Point Axis × Point Axis => e.2
  let pairs := (A ×ˢ A).filter fun z => d = z.1-z.2
  have h : Set.InjOn f ↑pairs := by
    intro x hx y hy e
    have eq := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    change x.2 = y.2 at e
    rw [e] at eq
    exact Prod.ext (sub_left_inj.mp eq) e
  have sub : pairs.image f ⊆ A := by
    intro q hq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    exact (mem_product.mp (mem_filter.mp ht).1).2
  exact (card_image_iff.mpr h).symm.le.trans (card_le_card sub)

theorem digit_small (v : s.volume < 128) (m j : ℕ) :
    histogram s m j < 128 :=
  (lag_bound _ _).trans_lt ((card_pixels s m).trans_lt v)

theorem number_step (s : Shape) (m n : ℕ) :
    number s m (n+1) = number s m n + 128^n * histogram s m n := by
  rw [number,number,sum_range_succ,mul_comm (histogram s m n)]

theorem number_lt (v : s.volume < 128) (m n : ℕ) : number s m n < 128^n := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    have e := Nat.mul_le_mul_left (128^n)
      (show histogram s m n ≤ 127 from Nat.le_of_lt_succ (digit_small v m n))
    rw [number_step,pow_succ]
    omega

theorem prefix_eq (v : s.volume < 128) (m j n : ℕ) (e : j ≤ n) :
    number s m n % 128^j = number s m j := by
  induction n, e using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (number_lt v m j)
  | succ n e ih =>
    rw [number_step,show 128^n = (128:ℕ)^j * 128^(n-j) by rw [← pow_add,Nat.add_sub_of_le e],
      Nat.mul_assoc,Nat.add_mul_mod_self_left,ih]

theorem digit_ok (v : s.volume < 128) (h : j < (pad s).volume) :
    digit (history s m) j = histogram s m j := by
  rw [digit,Nat.shiftRight_eq_div_pow,show 127 = (2:ℕ)^7 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod,pow_mul,show (2:ℕ)^7 = 128 by decide,
    ← Nat.mod_mul_right_div_self,← pow_succ,packed,prefix_eq v m _ _ h,
    number_step,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (number_lt v m j),Nat.zero_add]

theorem off_grid (e : d + origin s ∉ box (dims (pad s))) :
    correlation (pixels s m) d = 0 := by
  rw [correlation,card_eq_zero,eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨occ,rfl⟩ := mem_filter.mp hz
  obtain ⟨a,b⟩ := mem_product.mp occ
  exact e (in_pad (inside _ _ a) (inside _ _ b))

theorem power_iff (v : s.volume < 128) :
    samePower s m b = true ↔ Homometric (pixels s m) (pixels s b) := by
  rw [samePower,beq_iff_eq]
  constructor
  · intro e d
    by_cases h : d + origin s ∈ box (dims (pad s))
    · have t := congrArg (fun x => digit x (pos (pad s) (d+origin s))) e
      simp only [digit_ok v (pos_lt h),histogram,lag,voxel_pos h,add_sub_cancel_right] at t
      exact t
    rw [off_grid h,off_grid h]
  intro e
  unfold Homometric at e
  simp only [packed,number,histogram,e]

def lags (A : Routing.Mask Axis) :=
  (A ×ˢ A).image (fun z => z.1-z.2)

theorem nonzero_iff {A : Routing.Mask Axis} : correlation A d ≠ 0 ↔ d ∈ lags A := by
  rw [correlation,← Nat.pos_iff_ne_zero,card_pos,lags,mem_image]
  simp only [Finset.Nonempty,mem_filter,eq_comm (a:=d)]

theorem active (v : s.volume < 128) (m : ℕ) :
    used s (history s m) = (lags (pixels s m)).card := by
  let bins := (range (pad s).volume).filter (fun i => digit (history s m) i ≠ 0)
  have h : used s (history s m) = bins.card := by
    unfold bins
    have sum1 (S : Finset ℕ) : S.card = ∑ _i ∈ S, 1 := by simp
    rw [used,total_sum,sum1,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases e : digit (history s m) i = 0 <;> simp [e]
  have equiv : bins.image (lag s) = lags (pixels s m) := by
    ext d
    rw [mem_image,← nonzero_iff]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨a,b⟩ := mem_filter.mp hi
      rw [digit_ok v (mem_range.mp a)] at b
      exact b
    intro nz
    have on : d + origin s ∈ box (dims (pad s)) := by
      by_contra t
      exact nz (off_grid t)
    have e : lag s (pos (pad s) (d + origin s)) = d := by
      rw [lag,voxel_pos on,add_sub_cancel_right]
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (pos_lt on),
      by rwa [digit_ok v (pos_lt on),histogram,e]⟩,e⟩
  rw [h,← equiv,card_image_of_injective]
  intro i j e
  simp only [lag,sub_left_inj] at e
  simpa only [pos_voxel] using congrArg (pos (pad s)) e

end Diffraction.Atlas
