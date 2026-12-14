import Diffraction.Family.Histogram
import Diffraction.Counts

/-! Three-row designs. Projecting the correlation onto its vertical coordinate
recovers the two product identities for the row populations. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family.Three
open General Finset AddMonoidAlgebra
variable {w g : ℕ} {p q : XY}

def fullRow (w : ℕ) (p : XY) : Prop :=
  ∃ j : ℕ, j < 3 ∧ ∀ x : ℕ, x < w → atXY p x j = 1

def emptyColumns (w : ℕ) (q : XY) : Finset ℕ :=
  (range w).filter (fun x => atXY q x 0 = 0 ∧ atXY q x 1 = 0 ∧ atXY q x 2 = 0)

theorem empty_iff (hq : InBox w 3 q) (x : ℕ) :
    x ∈ emptyColumns w q ↔ x < w ∧ ∀ y : ℤ, atXY q x y = 0 := by
  simp only [emptyColumns,mem_filter,mem_range]
  constructor
  · rintro ⟨hx,h₀,h₁,h₂⟩
    refine ⟨hx,?_⟩
    intro y
    by_contra h
    have := hq x y h
    rcases show y=0 ∨ y=1 ∨ y=2 by omega with rfl | rfl | rfl <;> contradiction
  · exact fun h => ⟨h.1,h.2 0,h.2 1,h.2 2⟩

/-- No electrical resilience is assumed in the three-row width question. -/
structure Admissible (w g : ℕ) (p q : XY) : Prop where
  positive : 0 < w
  boxA : InBox w 3 p
  boxB : InBox w 3 q
  binaryA : Binary p
  binaryB : Binary q
  ends : ∀ x y : ℤ, x = 0 ∨ x = (w:ℤ)-1 → atXY p x y = atXY q x y
  homometric : corr p = corr q
  full : fullRow w p
  empty : (emptyColumns w q).card = g

def pop (w : ℕ) (p : XY) (j : ℕ) : ℤ := ∑ x ∈ range w, atXY p x j

theorem pop_nonneg (bp : Binary p) (w j : ℕ) : 0 ≤ pop w p j := by
  rw [pop,row_count bp]
  omega

theorem pop_full (bp : Binary p) (w j : ℕ) :
    pop w p j = w ↔ ∀ x : ℕ, x < w → atXY p x j = 1 := by
  rw [pop,row_count bp,Nat.cast_inj]
  have sub : rowSites (occupied p) w j ⊆ range w := fun _ hx =>
    mem_range.mpr (rowSites_mem.mp hx).1
  constructor
  · intro hw x hx
    have e := eq_of_subset_of_card_le sub (by rw [hw,card_range])
    exact (rowSites_mem.mp (e.symm ▸ mem_range.mpr hx : x ∈ rowSites (occupied p) w j)).2
  · intro h
    have e : rowSites (occupied p) w j = range w :=
      subset_antisymm sub (fun x hx =>
        rowSites_mem.mpr ⟨mem_range.mp hx,h x (mem_range.mp hx)⟩)
    rw [e,card_range]

theorem pop_missing (a : Admissible w g p q) (hg : 0 < g) (j : ℕ) :
    pop w q j < w := by
  have le : pop w q j ≤ w := by
    rw [pop,row_count a.binaryB]
    have sub : rowSites (occupied q) w j ⊆ range w := fun _ hx =>
      mem_range.mpr (rowSites_mem.mp hx).1
    have := card_le_card sub
    rw [card_range] at this
    omega
  refine lt_of_le_of_ne le (fun e => ?_)
  have ne : (emptyColumns w q).Nonempty := card_pos.mp (a.empty.symm ▸ hg)
  obtain ⟨x,hx⟩ := ne
  obtain ⟨hx,hz⟩ := (empty_iff a.boxB x).mp hx
  have := (pop_full a.binaryB w j).mp e x hx
  rw [hz] at this
  contradiction

def triple (a b c : ℤ) : Y := single 0 a + single 1 b + single 2 c

theorem column_eq (hp : InBox w 3 p) (x : ℤ) :
    p.coeff x = triple (atXY p x 0) (atXY p x 1) (atXY p x 2) := by
  calc
    _ = ∑ j ∈ (p.coeff x).coeff.support, single j (atXY p x j) :=
      (sum_coeff_single (p.coeff x)).symm
    _ = ∑ j ∈ range 3, single (j:ℤ) (atXY p x j) := by
      apply sum_nats _ _ (row_bound hp _)
      intro j hj
      rw [show atXY p x j = 0 from Finsupp.notMem_support_iff.mp hj, single_zero]
    _ = _ := by simp [sum_range_succ,triple]

private def project : XY →+* Y :=
  liftNCRingHom (RingHom.id Y) 1 (fun _ _ => Commute.all _ _)

private theorem project_turn (p : XY) : project (turn p) = revY (project p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | single x v => simp only [turn_single,project,liftNCRingHom_single,RingHom.id_apply,MonoidHom.one_apply,mul_one]

private theorem project_eq (hp : InBox w 3 p) :
    project p = triple (pop w p 0) (pop w p 1) (pop w p 2) := by
  calc
    _ = project (∑ x ∈ Columns p, single x (p.coeff x)) :=
      congrArg project (sum_coeff_single p).symm
    _ = ∑ x ∈ Columns p, p.coeff x := by simp only [map_sum,project,liftNCRingHom_single,RingHom.id_apply,MonoidHom.one_apply,mul_one]
    _ = ∑ x ∈ range w, p.coeff x :=
      sum_nats _ _ (col_bound hp) (fun _ h => Finsupp.notMem_support_iff.mp h)
    _ = _ := by
      simp only [column_eq hp,triple,pop,← singleAddHom_apply,map_sum,sum_add_distrib,
        Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]

private theorem triple_adj (a b c : ℤ) :
    (triple a b c * revY (triple a b c)).coeff 1 = b*(a+c) := by
  simp only [triple,map_add,revY_single,add_mul,mul_add,single_mul_single,coeff_add,
    coeff_single,Finsupp.add_apply,Finsupp.single_apply]
  norm_num
  ring

private theorem triple_outer (a b c : ℤ) :
    (triple a b c * revY (triple a b c)).coeff 2 = a*c := by
  simp only [triple,map_add,revY_single,add_mul,mul_add,single_mul_single,coeff_add,
    coeff_single,Finsupp.add_apply,Finsupp.single_apply]
  norm_num [mul_comm]

private theorem sum_pop (a : Admissible w g p q) :
    pop w p 0 + pop w p 1 + pop w p 2 = pop w q 0 + pop w q 1 + pop w q 2 := by
  have hp := conserve a.boxA a.boxA a.binaryA a.binaryA rfl 0
  have hq := conserve a.boxA a.boxB a.binaryA a.binaryB a.homometric 0
  have h := hp.symm.trans hq
  simp only [pairs_zero, sum_range_succ, sum_range_zero, zero_add] at h
  simp only [pop,row_count a.binaryA,row_count a.binaryB,← Nat.cast_add,h]

/-- The full row must be in the middle. The partner's middle population
equals the sum of the two outer populations of the first mask. -/
theorem projected (a : Admissible w g p q) (hg : 0 < g) :
    pop w p 1 = w ∧ pop w q 1 = pop w p 0 + pop w p 2 ∧
    pop w q 0 + pop w q 2 = w ∧ pop w p 0 * pop w p 2 = pop w q 0 * pop w q 2 := by
  have he := congrArg project a.homometric
  simp only [corr,map_mul,project_turn,project_eq a.boxA,project_eq a.boxB] at he
  have adj := congrArg (fun v : Y => v.coeff 1) he
  have outer := congrArg (fun v : Y => v.coeff 2) he
  simp only [triple_adj] at adj
  simp only [triple_outer] at outer
  have sum := sum_pop a
  have full : pop w p 0 = w ∨ pop w p 1 = w ∨ pop w p 2 = w := by
    obtain ⟨j,hj,hx⟩ := a.full
    have h := (pop_full a.binaryA w j).mpr hx
    rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl | rfl | rfl <;> tauto
  have mid := Counts.full_row_inside sum adj outer (pop_missing a hg _) (pop_missing a hg _)
    (pop_missing a hg _) (pop_nonneg a.binaryA _ _) (pop_nonneg a.binaryA _ _) full
  rw [mid] at sum adj
  obtain ⟨m,e⟩ := Counts.projected_counts sum adj (pop_missing a hg _)
  exact ⟨mid,m,e,outer⟩

end Diffraction.Family.Three
