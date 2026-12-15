import Diffraction.Family.Classification
import Mathlib.Data.Set.Card

/-! Fixing the smaller exterior row of the second member at the bottom
leaves exactly two orientations. The two ordered pairs differ by a
simultaneous horizontal reflection. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family
open General Finset Three
variable {p q : XY} {g w : ℕ}

def negateX : XY →+* XY :=
  AddMonoidAlgebra.mapDomainRingHom Y (AddEquiv.neg ℤ).toAddMonoidHom

def reflectX (w : ℕ) (p : XY) : XY := dot (w-1) 0 1 * negateX p

@[simp] theorem negateX_at (p : XY) (x y : ℤ) : atXY (negateX p) x y = atXY p (-x) y :=
  by rw [negateX,atXY,coeff_neg_dom]; rfl

@[simp] theorem reflectX_at (w : ℕ) (p : XY) (x y : ℤ) :
    atXY (reflectX w p) x y = atXY p (w-1-x) y := by
  rw [reflectX,shift,negateX_at,neg_sub,sub_zero]

theorem reflectX_corr (p : XY) (w : ℕ) : corr (reflectX w p) = negateX (corr p) := by
  have swap : turn (negateX p) = negateX (turn p) := by
    apply plane_ext
    intros
    simp
  rw [corr,reflectX,map_mul,swap,mul_mul_mul_comm,dot_turn,dot_mul,add_neg_cancel,
    neg_zero,zero_add,mul_one,dot_zero,one_mul,corr,map_mul]

theorem reflectX_box (h : InBox w 3 p) : InBox w 3 (reflectX w p) := by
  intro x y hxy
  rw [reflectX_at] at hxy
  have := h _ _ hxy
  omega

theorem reflectX_admissible (h : Admissible w g p q) :
    Admissible w g (reflectX w p) (reflectX w q) := by
  refine ⟨h.positive,reflectX_box h.boxA,reflectX_box h.boxB,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    rw [reflectX_at]
    exact h.binaryA _ _
  · intro x y
    rw [reflectX_at]
    exact h.binaryB _ _
  · intro x y hx
    rw [reflectX_at,reflectX_at]
    exact h.ends _ _ (by omega)
  · rw [reflectX_corr,reflectX_corr,h.homometric]
  · obtain ⟨j,hj,full⟩ := h.full
    refine ⟨j,hj,fun x hx => ?_⟩
    rw [reflectX_at,show (w:ℤ)-1-x = ((w-1-x:ℕ):ℤ) by omega]
    exact full _ (by omega)
  · rw [← h.empty]
    refine card_bij' (fun x _ => w-1-x) (fun x _ => w-1-x) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨lt,z⟩ := (empty_iff (reflectX_box h.boxB) x).mp hx
      refine (empty_iff h.boxB _).mpr ⟨by omega,fun y => ?_⟩
      simpa only [reflectX_at,show (w:ℤ)-1-x = ((w-1-x:ℕ):ℤ) by omega] using z y
    · intro x hx
      obtain ⟨lt,z⟩ := (empty_iff h.boxB x).mp hx
      refine (empty_iff (reflectX_box h.boxB) _).mpr ⟨by omega,fun y => ?_⟩
      rw [reflectX_at,show (w:ℤ)-1-((w-1-x:ℕ):ℤ) = x by omega]
      exact z y
    · intro x hx
      have := (mem_range.mp (mem_filter.mp hx).1)
      omega
    · intro x hx
      have := (mem_range.mp (mem_filter.mp hx).1)
      omega

theorem reflectX_pop (w y : ℕ) (q : XY) : pop w (reflectX w q) y = pop w q y := by
  unfold pop
  refine sum_bij' (fun i _ => w-1-i) (fun i _ => w-1-i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_range] at hi ⊢; omega
  · intro i hi; rw [mem_range] at hi ⊢; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro i hi; rw [mem_range] at hi; omega
  · intro i hi
    rw [mem_range] at hi
    rw [reflectX_at,show (w:ℤ)-1-i = ((w-1-i:ℕ):ℤ) by omega]

theorem bottom_lt (g : ℕ) : pop (7*g+5) (B 1 g) 2 < pop (7*g+5) (B 1 g) 0 := by
  rw [pop,pop,row_count (binary_B _ _),row_count (binary_B _ _),Nat.cast_lt]
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨0,?_,?_⟩ <;> rw [rowSites_mem,board_B] <;> unfold Repeater.dead <;> omega
  · intro i hi
    rw [rowSites_mem,board_B] at hi ⊢
    unfold Repeater.dead at *
    omega

theorem determined {p q : XY} (h : Admissible (7*g+5) g p q)
    (small : pop (7*g+5) q 2 ≤ pop (7*g+5) q 0)
    (eq : SameClass (7*g+5) p q (A 1 g) (B 1 g)) :
    (p,q) = (A 1 g,B 1 g) ∨
    (p,q) = (reflectX (7*g+5) (A 1 g),reflectX (7*g+5) (B 1 g)) := by
  let w := 7*g+5
  obtain ⟨x,y,same⟩ := eq
  let P := if x then reflectX w (A 1 g) else A 1 g
  let Q := if x then reflectX w (B 1 g) else B 1 g
  have agree (i j : ℕ) (hi : i < w) (hj : j < 3) :
      atXY p i j = atXY P i (if y then 2-j else j : ℕ) ∧
      atXY q i j = atXY Q i (if y then 2-j else j : ℕ) := by
    specialize same i j hi hj
    unfold P Q
    cases x
    · exact same
    · simp only [↓reduceIte,reflectX_at,show (w:ℤ)-1-i = ((w-1-i:ℕ):ℤ) by omega]
      exact same
  have no : y = false := by
    by_contra! ne
    have yes := Bool.eq_true_of_not_eq_false ne
    have strict : pop w Q 2 < pop w Q 0 := by
      unfold Q
      split
      · rw [reflectX_pop,reflectX_pop]
        exact bottom_lt _
      · exact bottom_lt _
    have rev (j : ℕ) (hj : j < 3) : pop w q j = pop w Q (2-j) := by
      apply sum_congr rfl
      intro i hi
      simpa only [yes,↓reduceIte] using (agree i j (mem_range.mp hi) hj).2
    exact strict.not_ge ((rev 2 (by decide)).symm.le.trans
      (small.trans (rev 0 (by decide)).le))
  have boxP : InBox w 3 P := by
    unfold P; split
    · exact reflectX_box (box_A _ _)
    · exact box_A _ _
  have boxQ : InBox w 3 Q := by
    unfold Q; split
    · exact reflectX_box (box_B _ _)
    · exact box_B _ _
  have both (i j : ℤ) : atXY p i j = atXY P i j ∧ atXY q i j = atXY Q i j := by
    by_cases inside : 0 ≤ i ∧ i < w ∧ 0 ≤ j ∧ j < 3
    · simpa [no,Int.toNat_of_nonneg inside.1,Int.toNat_of_nonneg inside.2.2.1]
        using agree i.toNat j.toNat (by omega) (by omega)
    · have zero {f : XY} (b : InBox w 3 f) : atXY f i j = 0 := by
        by_contra ne
        exact inside (b i j ne)
      rw [zero h.boxA,zero h.boxB,zero boxP,zero boxQ]
      exact ⟨rfl,rfl⟩
  have ep : p = P := plane_ext (fun i j => (both i j).1)
  have eq : q = Q := plane_ext (fun i j => (both i j).2)
  rw [ep,eq]
  unfold P Q
  cases x
  · exact .inl rfl
  · exact .inr rfl

def ordered (w g : ℕ) : Set (XY × XY) :=
  {z | Admissible w g z.1 z.2 ∧ pop w z.2 2 ≤ pop w z.2 0}

theorem ordered_set (all : ∀ p q, Admissible (7*g+5) g p q →
    SameClass (7*g+5) p q (A 1 g) (B 1 g)) :
    ordered (7*g+5) g = {(A 1 g,B 1 g),
      (reflectX (7*g+5) (A 1 g),reflectX (7*g+5) (B 1 g))} := by
  ext ⟨p,q⟩
  rw [Set.mem_insert_iff,Set.mem_singleton_iff]
  exact ⟨fun h => determined h.1 h.2 (all _ _ h.1),by
    rintro (e|e) <;> rw [e]
    · exact ⟨width_example g,(bottom_lt g).le⟩
    · exact ⟨reflectX_admissible (width_example g),by
        change pop _ (reflectX _ _) _ ≤ pop _ (reflectX _ _) _
        rw [reflectX_pop,reflectX_pop]
        exact (bottom_lt g).le⟩⟩

theorem ordered_two (all : ∀ p q, Admissible (7*g+5) g p q →
    SameClass (7*g+5) p q (A 1 g) (B 1 g)) :
    (ordered (7*g+5) g).ncard = 2 := by
  rw [ordered_set all]
  apply Set.ncard_pair
  intro eq
  have e := congrArg (fun z : XY × XY => atXY z.1 0 0) eq
  change atXY (A 1 g) 0 0 = atXY (reflectX (7*g+5) (A 1 g)) 0 0 at e
  rw [reflectX_at,A_at,A_at,flag_true _,flag_false _] at e
  · contradiction
  · unfold Repeater.live
    omega
  · unfold Repeater.live
    omega

theorem widths_processed : (∑ g ∈ Icc 1 11, (Ioc (6*g) (7*g+5)).card : ℕ) = 121 := by
  decide +kernel

end Diffraction.Family
