import Diffraction.Family.Masks
import Diffraction.General.FourierGrid

/-! Reading autocorrelation bins as counts in an ordinary finite rectangle. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family
open General Finset
variable {w h : ℕ} {p q : XY}

theorem sum_nats {n : ℕ} {M : Type*} [AddCommMonoid M] (s : Finset ℤ) (f : ℤ → M)
    (bounds : ∀ i ∈ s, 0 ≤ i ∧ i < n) (zero : ∀ i ∉ s, f i = 0) :
    ∑ i ∈ s, f i = ∑ i ∈ range n, f i := by
  have sub : s ⊆ (range n).image (fun i : ℕ => (i : ℤ)) := by
    intro i hi
    have := bounds i hi
    exact mem_image.mpr ⟨i.toNat,mem_range.mpr (by omega),by omega⟩
  rw [sum_subset sub (fun i _ => zero i), sum_image]
  exact (Nat.cast_injective (R := ℤ)).injOn

theorem col_bound (hp : InBox w h p) : ∀ x ∈ Columns p, 0 ≤ x ∧ x < w := by
  intro x hx
  have ne : p.coeff x ≠ 0 := Finsupp.mem_support_iff.mp hx
  have ex : ∃ y, atXY p x y ≠ 0 := by
    by_contra! h
    exact ne (AddMonoidAlgebra.ext (Finsupp.ext h))
  obtain ⟨y,hy⟩ := ex
  exact ⟨(hp x y hy).1,(hp x y hy).2.1⟩

theorem row_bound (hp : InBox w h p) (x : ℤ) :
    ∀ y ∈ (p.coeff x).coeff.support, 0 ≤ y ∧ y < h :=
  fun y hy => (hp x y (Finsupp.mem_support_iff.mp hy)).2.2

/-- Offsets are added to the first site, so the corresponding lag has the
opposite sign. Coefficients of the second site already vanish off the box. -/
theorem corr_rect (hp : InBox w h p) (a b : ℤ) :
    atXY (corr p) (-a) (-b) = ∑ x ∈ range w, ∑ y ∈ range h,
      atXY p x y * atXY p ((x:ℤ)+a) ((y:ℤ)+b) := by
  simp only [corr_coefficient, sub_neg_eq_add]
  rw [sum_nats (Columns p) _ (col_bound hp)]
  · apply sum_congr rfl
    intro x _
    exact sum_nats _ _ (row_bound hp x) (fun y hy =>
      mul_eq_zero_of_left (Finsupp.notMem_support_iff.mp hy) _)
  · intro x hx
    have z : p.coeff x = 0 := Finsupp.notMem_support_iff.mp hx
    simp [z]

open scoped Classical in
def columnSites (P : Barrier.Board) (h x : ℕ) : Finset ℕ := (range h).filter (P x)

open scoped Classical in
def rowSites (P : Barrier.Board) (w y : ℕ) : Finset ℕ := (range w).filter (fun x => P x y)

@[simp] theorem columnSites_mem {P : Barrier.Board} {x y : ℕ} :
    y ∈ columnSites P h x ↔ y < h ∧ P x y := by simp [columnSites]

@[simp] theorem rowSites_mem {P : Barrier.Board} {x y : ℕ} :
    x ∈ rowSites P w y ↔ x < w ∧ P x y := by simp [rowSites]

def pairs (d : ℕ) (P : Barrier.Board) : Barrier.Board := fun x y => P x y ∧ P (x+d) y

@[simp] theorem pairs_zero (P : Barrier.Board) : pairs 0 P = P := by
  funext x y
  simp [pairs]

theorem occupied_bound (hp : InBox w h p) {x y : ℕ} (he : occupied p x y) :
    x < w ∧ y < h := by
  have := hp x y (show atXY p x y ≠ 0 from ne_zero_of_eq_one he)
  omega

theorem cell_flag (hp : Binary p) (x y : ℕ) : atXY p x y = flag (occupied p x y) := by
  rcases hp x y with h | h <;> simp [occupied,flag,h]

theorem row_count (hp : Binary p) (w y : ℕ) :
    ∑ x ∈ range w, atXY p x y = ((rowSites (occupied p) w y).card:ℤ) := by
  simp only [cell_flag hp,flag,sum_boole,rowSites]

private theorem shift_bin (hp : InBox w h p) (hb : Binary p) (d : ℕ) :
    atXY (corr p) (-(d:ℤ)) 0 =
      ∑ x ∈ range w, ∑ y ∈ range h, flag (pairs d (occupied p) x y) := by
  have h := corr_rect hp d 0
  simp only [neg_zero, add_zero, ← Nat.cast_add] at h
  rw [h]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  rcases hb x y with h₁ | h₁ <;> rcases hb (x+d) y with h₂ | h₂ <;>
    simp [pairs,occupied,h₁,h₂,flag]

/-- At d = 0 this counts cells. At d = 1 it counts horizontal bonds. -/
theorem conserve (hp : InBox w h p) (hq : InBox w h q) (bp : Binary p) (bq : Binary q)
    (eq : corr p = corr q) (d : ℕ) :
    ∑ x ∈ range w, (columnSites (pairs d (occupied p)) h x).card =
      ∑ y ∈ range h, (rowSites (pairs d (occupied q)) w y).card := by
  have h₁ := shift_bin hp bp d
  have h₂ := shift_bin hq bq d
  rw [eq] at h₁
  rw [sum_comm] at h₂
  apply Nat.cast_injective (R := ℤ)
  simpa only [Nat.cast_sum,flag,sum_boole,columnSites,rowSites] using h₁.symm.trans h₂

end Diffraction.Family
