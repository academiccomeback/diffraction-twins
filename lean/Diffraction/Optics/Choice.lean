import Diffraction.Optics.Toggles

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Every smaller edit set has a decreasing list of toggles. The two
largest indices, when both exist, supply a key for a subproblem. -/

variable {n a b e i w : ℕ} {f : Check}

def visits (n a : ℕ) (f : Check) : Prop :=
  f a (spread n a) (spread n (rev n a)) = true

theorem visit_flip (hi : i < n) (a : ℕ) (f : Check) :
    visits n a (flip n i f) ↔ visits n (a ^^^ bit i) f := by
  rw [visits,visits,spread_xor hi,rev_xor hi,spread_xor (by omega : n-1-i<n)]
  rfl

theorem visit_choose (n a e w : ℕ) (f : Check) :
    visits n a (choose n f (e+1) w) ↔
    ∀ i < w, visits n a (flip n i (choose n f e i)) := by
  simp only [visits,choose,every_iff]

theorem choose_ok (ha : a < 2^n) (hb : b < 2^n)
    (lim : ∀ i ∈ changes n a b, i < w) (size : (changes n a b).card = e)
    (test : visits n a (choose n f e w)) : visits n b f := by
  induction e generalizing a w with
  | zero =>
    rw [unchanged ha hb size,choose] at test
    exact test
  | succ e ih =>
    have ne : (changes n a b).Nonempty := card_pos.mp (by omega)
    let i := (changes n a b).max' ne
    have mem : i ∈ changes n a b := max'_mem _ _
    have hi := (chosen.mp mem).1
    have branch := (visit_choose _ _ _ _ _).mp test i (lim i mem)
    rw [visit_flip hi] at branch
    refine ih (Nat.xor_lt_two_pow ha (bit_small hi)) ?_ ?_ branch
    · intro j hj
      rw [toggle_diff mem,mem_erase] at hj
      exact lt_of_le_of_ne (le_max' _ _ hj.2) hj.1
    rw [toggle_diff mem,card_erase_of_mem mem,size,Nat.add_sub_cancel]

theorem blocks (t : ∀ k < keys n e, visits n a (block n f e k)) :
    visits n a (choose n f e n) := by
  match e with
  | 0 => exact t 0 (by simp [keys])
  | 1 =>
    rw [visit_choose]
    intro i h
    exact t i h
  | e+2 =>
    rw [visit_choose]
    intro i hi
    rw [visit_flip hi,visit_choose]
    intro j hj
    have lim : i*n+j < n*n := by
      have m := Nat.mul_le_mul_right n hi
      rw [Nat.succ_mul] at m
      omega
    have b := t (i*n+j) lim
    have div : (i*n+j)/n = i := by
      rw [add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt (by omega),zero_add]
    rw [block,div,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (by omega),if_pos hj,
      visit_flip hi] at b
    exact b

theorem all_flips (ha : a < 2^n) (hb : b < 2^n) (fee : wt n a b = e)
    (t : ∀ k < keys n e, visits n a (block n f e k)) : visits n b f :=
  choose_ok ha hb (fun _ h => (chosen.mp h).1) ((amount n a b).trans fee) (blocks t)


theorem first_difference (size : (changes n a b).card = e+1) :
    ∃ i < n, i ∈ changes n a b ∧
      (changes n (a ^^^ bit i) b).card = e ∧
      ∀ j ∈ changes n (a ^^^ bit i) b, j < i := by
  have ne : (changes n a b).Nonempty := card_pos.mp (by omega)
  let i := (changes n a b).max' ne
  have h : i ∈ changes n a b := max'_mem _ _
  refine ⟨i,(chosen.mp h).1,h,?_,?_⟩
  · rw [toggle_diff h,card_erase_of_mem h,size,Nat.add_sub_cancel]
  intro j hj
  rw [toggle_diff h,mem_erase] at hj
  exact lt_of_le_of_ne (le_max' _ _ hj.2) hj.1

theorem key_exists (ha : a < 2^n) (hb : b < 2^n) (fee : wt n a b = e) :
    ∃ k < keys n e, ∀ f, visits n a (block n f e k) → visits n b f := by
  have m := (amount n a b).trans fee
  match e with
  | 0 =>
    rw [unchanged ha hb m]
    exact ⟨0,by simp [keys],fun _ x => x⟩
  | 1 =>
    obtain ⟨i,hi,_,z,_⟩ := first_difference m
    have x := unchanged (Nat.xor_lt_two_pow ha (bit_small hi)) hb z
    exact ⟨i,hi,fun f h => x ▸ (visit_flip hi a f).mp h⟩
  | e+2 =>
    obtain ⟨i,hi,_,d,t⟩ := first_difference m
    obtain ⟨j,hj,mem,size,lim⟩ := first_difference d
    have hji := t j mem
    have hh : i*n+j < n*n := by
      have m := Nat.mul_le_mul_right n hi
      rw [Nat.succ_mul] at m
      omega
    refine ⟨i*n+j,hh,?_⟩
    intro f ok
    have div : (i*n+j)/n = i := by
      rw [add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hj,zero_add]
    rw [block,div,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj,if_pos hji,
      visit_flip hi,visit_flip hj] at ok
    exact choose_ok (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ha (bit_small hi))
      (bit_small hj)) hb lim size ok

end Diffraction.Optics
