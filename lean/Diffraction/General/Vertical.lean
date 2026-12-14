import Diffraction.General.Count
import Diffraction.General.CountHalf
import Mathlib.Data.Fintype.Sum

/-! Vertical obstructions for Theorem 11. Count each integer coefficient as
a multiset of signed units. The output interval grows by at most 9n. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open Finset AddMonoidAlgebra

namespace Vertical
variable {n w : ℕ}

private def Bounded (w : ℕ) (f : Y) : Prop :=
  ∀ i ∈ f.coeff.support, -(w:ℤ) ≤ i ∧ i ≤ (w:ℤ)

/-- One signed unit in the interval [-w,w]. -/
private abbrev UnitAddr (w : ℕ) := Fin (2*w+1) × Bool

private def term (x : UnitAddr w) : Y :=
  single ((x.1.val:ℤ)-w) (if x.2 then 1 else -1)

private theorem encode_coeff (i c : ℤ) (hi : -(w:ℤ) ≤ i ∧ i ≤ (w:ℤ)) :
    ∃ x : UnitAddr w, c.natAbs • term x = single i c := by
  let j : Fin (2*w+1) := ⟨(i+w).toNat, by omega⟩
  have hj : (j.val:ℤ)-w = i := by dsimp only [j]; omega
  by_cases hc : 0 ≤ c
  · refine ⟨(j,true),?_⟩
    simp only [term, hj, if_true, smul_single, nsmul_eq_mul, mul_one, Int.natAbs_of_nonneg hc]
  · refine ⟨(j,false),?_⟩
    have neg : (c.natAbs:ℤ) = -c := by omega
    simp [term, hj, smul_single, neg]

/-- Split all coefficients into units and tag them by their place in the
triple. The list length is exactly the integer coefficient norm. -/
private theorem encode {A C : Type*} [AddCommMonoid C]
    (addr : UnitAddr w → A) (value : A → C) (place : Y →+ C)
    (hv : ∀ x, value (addr x) = place (term x))
    (f : Y) (hf : Bounded w f) :
    ∃ l : Multiset A, l.card = weight f ∧ (l.map value).sum = place f := by
  suffices ∀ s : Finset ℤ, s ⊆ f.coeff.support →
      ∃ l : Multiset A, l.card = ∑ i ∈ s, (f.coeff i).natAbs ∧
        (l.map value).sum = place (∑ i ∈ s, single i (f.coeff i)) by
    obtain ⟨l,hl,he⟩ := this f.coeff.support (Subset.refl _)
    refine ⟨l,hl,?_⟩
    rw [he]
    exact congrArg place (sum_coeff_single f)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0,by simp,by simp⟩
  | @insert i s hi ih =>
    intro sub
    obtain ⟨l,hl,he⟩ := ih (Subset.trans (subset_insert _ _) sub)
    obtain ⟨x,hx⟩ := encode_coeff i (f.coeff i) (hf i (sub (mem_insert_self _ _)))
    refine ⟨Multiset.replicate (f.coeff i).natAbs (addr x) + l, ?_, ?_⟩
    · rw [Multiset.card_add, Multiset.card_replicate, hl, sum_insert hi]
    · rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, he, hv, ← map_nsmul, hx, sum_insert hi, map_add]

private abbrev Addr (n : ℕ) := UnitAddr (10*n) ⊕ UnitAddr (10*n) ⊕ UnitAddr (19*n)

private theorem address_card (n : ℕ) : Fintype.card (Addr n) = 156*n+6 := by
  simp only [Addr, UnitAddr, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  omega

private abbrev Triple := Y × Y × Y

private def value : Addr n → Triple
  | .inl x => (term x, 0, 0)
  | .inr (.inl x) => (0, term x, 0)
  | .inr (.inr x) => (0, 0, term x)

private theorem encode_triple (f g h : Y) (hf : Bounded (10*n) f)
    (hg : Bounded (10*n) g) (hh : Bounded (19*n) h) :
    ∃ l : Multiset (Addr n), l.card = weight f + weight g + weight h ∧
      (l.map value).sum = (f,g,h) := by
  let a : Y →+ Triple := AddMonoidHom.inl _ _
  let b : Y →+ Triple := (AddMonoidHom.inr _ _).comp (AddMonoidHom.inl _ _)
  let c : Y →+ Triple := (AddMonoidHom.inr _ _).comp (AddMonoidHom.inr _ _)
  obtain ⟨p,hp,ep⟩ := encode Sum.inl (value (n:=n)) a (fun _ => rfl) f hf
  obtain ⟨q,hq,eq⟩ := encode (fun x => Sum.inr (Sum.inl x)) (value (n:=n)) b
    (fun _ => rfl) g hg
  obtain ⟨r,hr,er⟩ := encode (fun x => Sum.inr (Sum.inr x)) (value (n:=n)) c
    (fun _ => rfl) h hh
  refine ⟨p+q+r,?_,?_⟩
  · rw [Multiset.card_add, Multiset.card_add, hp, hq, hr]
  · rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, ep, eq, er]
    change (f,(0:Y),(0:Y)) + (0,g,0) + (0,0,h) = _
    simp

private def digit (x : Bool) : ℤ := if x then 1 else 0

private theorem digit_injective : Function.Injective digit := by
  intro x y
  cases x <;> cases y <;> simp [digit]

private theorem read_vertR (s : Word n) :
    vertR s = ∑ i : Fin n, single (-3-(9:ℤ)*i.val) (digit (s i)) := by
  apply sum_congr rfl
  intro i _
  rw [show -(9*(i.val:ℤ)+3) = -3-9*(i.val:ℤ) by ring]
  cases e : s i <;> simp [digit]

private theorem read_vert (s : Word n) :
    vert s = ∑ i : Fin n, single (3+(9:ℤ)*i.val) (digit (s i)) := by
  apply sum_congr rfl
  intro i _
  rw [add_comm (9*(i.val:ℤ)) 3]
  cases e : s i <;> simp [digit]

private theorem bounded_mul (s : Word n) (I : Fin n → ℤ)
    (hI : ∀ i, -9*(n:ℤ) ≤ I i ∧ I i ≤ 9*(n:ℤ))
    {f : Y} (hf : Bounded (10*n) f) :
    Bounded (19*n) ((∑ i : Fin n, single (I i) (digit (s i))) * f) := by
  intro k hk
  obtain ⟨x,hx,y,hy,e⟩ := Finset.mem_add.mp (support_coeff_mul_subset _ _ hk)
  rw [coeff_sum] at hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (Finsupp.support_finsetSum hx)
  rw [coeff_single] at hi
  have hx' : x = I i := mem_singleton.mp (Finsupp.support_single_subset hi)
  have := hI i
  have := hf y hy
  omega

private theorem output_bound (s : Word n) {f g : Y}
    (hf : Bounded (10*n) f) (hg : Bounded (10*n) g) :
    Bounded (19*n) (vertR s * f + vert s * g) := by
  rw [read_vertR, read_vert]
  intro i hi
  rw [coeff_add] at hi
  rcases mem_union.mp (Finsupp.support_add hi) with h | h
  · exact bounded_mul s (fun j => -3-9*(j.val:ℤ)) (fun j => by omega) hf i h
  · exact bounded_mul s (fun j => 3+9*(j.val:ℤ)) (fun j => by omega) hg i h

private def bad (c : Triple) (s : Word n) : Prop :=
  (c.1 ≠ 0 ∨ c.2.1 ≠ 0) ∧ vertR s * c.1 + vert s * c.2.1 = c.2.2

private theorem fiber_bound (hn : 2 ∣ n) (c : Triple) (S : Finset (Word n))
    (hs : ∀ s ∈ S, bad c s) : S.card ≤ 2^(n/2) := by
  obtain rfl | ⟨s,h⟩ := S.eq_empty_or_nonempty
  · simp
  apply half_solutions hn (-3) 3 9 (by decide) digit digit_injective
    c.1 c.2.1 c.2.2 (hs s h).1
  intro u hu
  simpa only [read_vertR, read_vert, Nat.cast_ofNat] using (hs u hu).2

end Vertical

open Vertical in
private theorem vertical_good {k : ℕ} {s : Word (1024*k)}
    (avoid : ∀ l : Multiset (Addr (1024*k)), l.card ≤ 28*k → ¬ bad (l.map value).sum s) :
    VGood k s := by
  intro f g ne small hf hg
  by_contra! out
  have bf : Bounded (10*(1024*k)) f := by
    intro i hi
    have := hf i hi
    omega
  have bg : Bounded (10*(1024*k)) g := by
    intro i hi
    have := hg i hi
    omega
  obtain ⟨l,hl,he⟩ := encode_triple f g _ bf bg (output_bound s bf bg)
  apply avoid l (by omega)
  rw [he]
  exact ⟨ne,rfl⟩

open Vertical in
/-- There is a length-1024k vertical string with both endpoints selected
and no small input pair yielding an output of weight at most 4k. -/
theorem vertical_exists (k : ℕ) (hk : 0 < k) :
    ∃ s : Word (1024*k), Ends s true ∧ VGood k s := by
  obtain ⟨size,_,gap⟩ := Packing.vertical_budget hk
  have length : 1024*k/2 = 512*k := by omega
  have hs : Fintype.card (Addr (1024*k)) < 28*k*2^13 := by rwa [address_card]
  have hg : (13+2)*(28*k)+(1024*k)/2 < 1024*k-2 := by rwa [length]
  obtain ⟨s,ends,avoid⟩ := avoid_sparse (n:=1024*k) true value bad hs hg
    (fiber_bound (by omega))
  exact ⟨s,ends,vertical_good avoid⟩

open Vertical in
theorem vertical_failure (k : ℕ) (hk : 0 < k) (S : Finset (Word (1024*k)))
    (fail : ∀ s ∈ S, ¬ VGood k s) : S.card ≤ 2^(932*k) := by
  have size : Fintype.card (Addr (1024*k)) < 28*k*2^13 := by
    rw [address_card]
    exact (Packing.vertical_budget hk).1
  rw [show 932*k = (13+2)*(28*k)+(1024*k)/2 by omega]
  refine sparse_failure value bad size (fiber_bound (by omega)) S ?_
  exact fun s hs av => fail s hs (vertical_good av)

end Diffraction.General
