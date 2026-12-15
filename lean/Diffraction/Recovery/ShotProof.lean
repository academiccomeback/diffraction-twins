import Diffraction.Recovery.ShotBound
import Diffraction.Recovery.ShotData

/-!
# Worst conditional error over a detector's admissible levels

The test checks all upper bounds and a witness for the lower bound.
The resulting interval contains the maximum of the exact infinite sums.
-/

set_option autoImplicit false
namespace Diffraction.Recovery.Shot

def row (xs : List Bin) (t n w l u d : ℕ) : Bool :=
  xs.all (fun b => check (wrong xs t b.2) (t*b.1) n (if b.1 == w then l else 0) u d)

noncomputable def error (xs : List Bin) (t : ℕ) (b : Bin) :=
  chance ((t:ℝ)*b.1) (wrong xs t b.2)

def Worst (xs : List Bin) (t l u d : ℕ) : Prop :=
  ∃ v ∈ xs, (∀ b ∈ xs, error xs t b ≤ error xs t v) ∧
    Interval l u d (error xs t v)

theorem row_correct {xs : List Bin} {t n l u d : ℕ} {w : Bin} (hw : w ∈ xs)
    (h : row xs t n w.1 l u d) : Worst xs t l u d := by
  have bounds (v : Bin) (hv : v ∈ xs) :
      Interval (if v.1 == w.1 then l else 0) u d (error xs t v) := by
    have h' := check_correct (List.all_eq_true.mp h v hv)
    rw [Nat.cast_mul] at h'
    exact h'
  have hn : xs.toFinset.Nonempty := ⟨w, List.mem_toFinset.mpr hw⟩
  obtain ⟨v,hv,he⟩ := Finset.exists_max_image xs.toFinset (error xs t) hn
  have hv' := List.mem_toFinset.mp hv
  refine ⟨v,hv',fun b hb => he b (List.mem_toFinset.mpr hb),?_,(bounds v hv').2⟩
  have hl := (bounds w hw).1
  rw [beq_self_eq_true,if_pos rfl] at hl
  exact hl.imp_right (fun e => e.trans_le (he w (List.mem_toFinset.mpr hw)))

/-- For a printed value k / d, both edges are strictly inside
the rounding cell (k ± 1/2) / d. -/
def Rounded (xs : List Bin) (t k d : ℕ) := Worst xs t (2*k-1) (2*k+1) (2*d)

def LessThan (xs : List Bin) (t d : ℕ) := Worst xs t 0 1 d

end Diffraction.Recovery.Shot

