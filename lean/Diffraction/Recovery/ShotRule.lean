import Diffraction.Recovery.LevelResults

/-!
# Shot-noise test. Nearest-level classification

The labels are false for A and true for B. The classifier uses only
integer counts. Its threshold comparison implements nearest-level
classification in real power units, including the lower-level tie rule.
-/

set_option autoImplicit false
namespace Diffraction.Recovery.Shot

abbrev Bin := ℕ × Bool

def Sorted (l : List Bin) := l.Pairwise fun a b => a.1 < b.1

def choose (t y : ℕ) (a : Bin) : List Bin → Bin
  | [] => a
  | b::l => if 2*y ≤ t*(a.1+b.1) then a else choose t y b l

def predict (l : List Bin) (t y : ℕ) : Bin :=
  match l with
  | [] => (0,false)
  | a::l => choose t y a l

def wrong (l : List Bin) (t : ℕ) (b : Bool) (y : ℕ) : Bool :=
  (predict l t y).2 != b

theorem cut (t y a b : ℕ) : 2*y ≤ t*(a+b) ↔ y ≤ (a+b)*t/2 := by
  rw [mul_comm t]
  omega

/-- A chosen entry is strictly closer than any smaller level and
at least as close as any larger level. -/
def Best (r : ℝ) (l : List Bin) (v : Bin) :=
  v ∈ l ∧ ∀ b ∈ l,
    |r - v.1| ≤ |r - b.1| ∧ (b.1 < v.1 → |r - v.1| < |r - b.1|)

private theorem left_nearer {a b r : ℝ} (h : a ≤ b) (hq : 2*r ≤ a+b) :
    |r-a| ≤ |r-b| := by
  rw [abs_of_nonpos (show r-b ≤ 0 by linarith),abs_le]
  constructor <;> linarith

private theorem right_nearer {a b r : ℝ} (h : a < b) (hq : a+b < 2*r) :
    |r-b| < |r-a| := by
  rw [abs_of_nonneg (show 0 ≤ r-a by linarith),abs_lt]
  constructor <;> linarith

private theorem test_iff {t : ℕ} (ht : 0 < t) (y a b : ℕ) :
    2*y ≤ t*(a+b) ↔ 2*((y:ℝ)/t) ≤ a+b := by
  rw [← mul_div_assoc,div_le_iff₀ (show 0 < (t:ℝ) by exact_mod_cast ht),mul_comm t]
  norm_cast

theorem choose_best {t y : ℕ} (ht : 0 < t) {a : Bin} {xs : List Bin}
    (hs : Sorted (a::xs)) : Best ((y:ℝ)/t) (a::xs) (choose t y a xs) := by
  induction xs generalizing a with
  | nil => simp [choose,Best]
  | cons b xs ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hs
    have hab := ha b (by simp)
    rw [choose]
    split
    next h =>
      refine ⟨by simp,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · simp
      have hau := ha u hu
      have hbu : b.1 ≤ u.1 := by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact le_rfl
        exact (List.pairwise_cons.mp hb).1 u hu |>.le
      refine ⟨left_nearer (by exact_mod_cast hau.le) ?_,fun h' => (not_lt.mpr hau.le h').elim⟩
      exact (test_iff ht y _ _ |>.mp h).trans (add_le_add_right (by exact_mod_cast hbu) _)
    next h =>
      obtain ⟨hm,he⟩ := ih hb
      refine ⟨List.mem_cons_of_mem _ hm,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · have hx := right_nearer (by exact_mod_cast hab : (u.1:ℝ) < b.1)
          (lt_of_not_ge (mt (test_iff ht y _ _).mpr h))
        have hy := lt_of_le_of_lt (he b (by simp)).1 hx
        exact ⟨hy.le,fun _ => hy⟩
      exact he u hu

theorem nearest {t y : ℕ} {l : List Bin} (ht : 0 < t) (hne : l ≠ [])
    (hs : Sorted l) : Best ((y:ℝ)/t) l (predict l t y) := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons a l => exact choose_best ht hs

end Diffraction.Recovery.Shot

