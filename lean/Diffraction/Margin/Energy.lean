import Diffraction.Margin.Score

set_option autoImplicit false
noncomputable section
namespace Diffraction.Margin
open Returns General AddMonoidAlgebra Finset
open scoped Pointwise


/-! Exact metric for histogram digits, including the population at zero
lag and the contribution of each reflected pair of displacements. -/

def tx (t : ℕ) : ℤ := ((t%11:ℕ):ℤ)-5
def ty (t : ℕ) : ℤ := ((t/11:ℕ):ℤ)-8
def bins (v : ℕ → ℤ) := ∑ t ∈ range 187, dot (tx t) (ty t) (v t)
def diff (S T : Pattern) (t : ℕ) : ℤ := (hist S t:ℤ)-hist T t
def distSq (S T : Pattern) : ℤ := ∑ t ∈ range 187, (diff S T t)^2

variable {S T : Pattern}

theorem bin_norm (v : ℕ → ℤ) :
    energy (bins v) = ∑ t ∈ range 187, (v t)^2 := by
  rw [← corr_origin,corr,bins,map_sum,Finset.sum_mul,atXY_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum,atXY_sum,sum_eq_single_of_mem i hi]
  · simp [dot_turn,dot_mul,sq]
  intro j _ hne
  rw [dot_turn,dot_mul,dot_at,if_neg]
  unfold tx ty
  omega

theorem dot_mult (t n : ℕ) : n • atBin t = dot (tx t) (ty t) n := by
  apply plane_ext
  intro x y
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,atXY_add,ih]
    change atXY _ x y + atXY (dot (tx t) (ty t) 1) x y = _
    rw [dot_at,dot_at,dot_at]
    split <;> simp

theorem histogram_energy (hs : Legal S) (ht : Legal T) :
    energy (corr (sheet S) - corr (sheet T)) = distSq S T := by
  have e : corr (sheet S) - corr (sheet T) = bins (diff S T) := by
    rw [corr_bins hs,corr_bins ht,← sum_sub_distrib,bins]
    refine sum_congr rfl fun i _ => ?_
    rw [dot_mult,dot_mult]
    apply plane_ext
    intro x y
    rw [atXY_sub,dot_at,dot_at,dot_at]
    split <;> simp [diff]
  rw [e,bin_norm];rfl

theorem reflection (hs : Legal S) {t : ℕ} (ht : t ≤ 186) :
    hist S (186-t) = hist S t := by
  unfold hist
  rw [sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have := lag_bound (hs _ hi)
  have := lag_bound (hs _ hj)
  have eq : bin j i = 186-t ↔ bin i j = t := by unfold bin;omega
  simp [eq]

theorem population (hs : Legal S) : hist S 93 = S.card := by
  have a (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) : bin i j = 93 ↔ i = j := by
    have := lag_bound (hs _ hj)
    unfold bin
    constructor
    · intro h;exact lag_inj (by omega)
    · intro e;subst i;omega
  have unit (i : ℕ) (hi : i ∈ S) : (∑ j ∈ S, if bin i j = 93 then 1 else 0 : ℕ) = 1 := by
    rw [sum_eq_single_of_mem i hi,if_pos ((a i hi i hi).mpr rfl)]
    exact fun j hj ne => if_neg (mt (a i hi j hj).mp (Ne.symm ne))
  rw [hist,sum_congr (s₂:=S) rfl unit]
  simp

theorem total_hist (hs : Legal S) : ∑ i ∈ range 187, (hist S i:ℤ) = (S.card:ℤ)^2 := by
  simpa [sq] using group_lags hs (fun _ => (1:ℤ))

theorem asymmetric_bound (hs : Legal S) (ht : Legal T) :
    (S.card:ℤ)^2 - (T.card:ℤ)^2 ≤ distSq S T := by
  rw [← total_hist hs,← total_hist ht,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold diff
  have e : ∀ z : ℤ, z ≤ z^2 := by
    intro z
    rcases le_or_gt z 0 with hz|hz
    · exact hz.trans (sq_nonneg _)
    nlinarith [show 1 ≤ z by omega]
  exact e _

theorem distance_symmetric (S T : Pattern) : distSq S T = distSq T S := by
  unfold distSq diff
  exact sum_congr rfl fun _ _ => sub_sq_comm _ _

theorem split_dist (hs : Legal S) (ht : Legal T) :
    distSq S T = 2*halfSq S T + ((S.card:ℤ)-T.card)^2 := by
  let g := fun t => (diff S T t)^2
  have ref : ∑ j ∈ range 93, g (94+j) = ∑ j ∈ range 93, g j := by
    rw [← Finset.sum_range_reflect g 93]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    have z : 94+j = 186-(93-1-j) := by omega
    simp only [g,diff,z,reflection hs (by omega : 93-1-j ≤ 186),
      reflection ht (by omega : 93-1-j ≤ 186)]
  have mid : g 93 = ((S.card:ℤ)-T.card)^2 := by simp [g,diff,population hs,population ht]
  change ∑ i ∈ range (94+93), g i = 2*(∑ i ∈ range 93, g i) + _
  rw [sum_range_add,ref,sum_range_succ,mid]
  ring

end Diffraction.Margin
