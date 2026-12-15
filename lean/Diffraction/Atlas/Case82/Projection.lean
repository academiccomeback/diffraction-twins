import Diffraction.Atlas.Case82.Board
import Diffraction.Atlas.Hist

/-!
# Two necessary integer projections of homometry

Use the evaluation X = 2²⁸ in the peeling direction. In transverse
coordinates (y,z) the weights are h^(y+4z), where h=1 or h=2.
The first choice records the six column populations. The second records
the columns themselves as twelve-bit numbers. Only the forward
implication from the full, nonperiodic correlations is needed.
-/

set_option autoImplicit false
namespace Diffraction.Atlas.Case82
open Finset Routing
open Enumeration.Manifest Enumeration.Grid

def X : ℕ := 2^28

def incoming (h i : ℕ) := X^(i%6)*h^(i/6)
def outgoing (h i : ℕ) := X^(5-i%6)*h^(11-i/6)

def lagWeight (h : ℕ) (d : Point Axis) :=
  X^(d 0 + 5).toNat * h^(d 1 + 4*d 2 + 11).toNat

theorem factor_pair {p q : Point Axis}
    (hp : p ∈ box (dims shape)) (hq : q ∈ box (dims shape)) (h : ℕ) :
    incoming h (pos shape p) * outgoing h (pos shape q) = lagWeight h (p-q) := by
  have a := congrFun (voxel_pos hp) 0
  have b := congrFun (voxel_pos hp) 1
  have c := congrFun (voxel_pos hp) 2
  have d := congrFun (voxel_pos hq) 0
  have e := congrFun (voxel_pos hq) 1
  have f := congrFun (voxel_pos hq) 2
  have u : pos shape q < 72 := pos_lt hq
  simp only [voxel,shape,xyz_x,xyz_y,xyz_z] at a b c d e f
  simp only [shape] at u
  rw [incoming,outgoing,mul_mul_mul_comm,← pow_add,← pow_add,lagWeight]
  simp only [Pi.sub_apply,shape]
  congr 2 <;> omega

private theorem totals_by_lag (A : Routing.Mask Axis) (w : Point Axis → ℕ)
    (D : Finset (Point Axis)) (hd : lags A ⊆ D) :
    ∑ pq ∈ A ×ˢ A,w (pq.1-pq.2) = ∑ d ∈ D, correlation A d * w d := by
  have h (d) : correlation A d * w d =
      ∑ pq ∈ A ×ˢ A,if d=pq.1-pq.2 then w d else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,correlation]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_ite_eq_of_mem']
  exact hd (mem_image.mpr ⟨p,hp,rfl⟩)

theorem projected {m n : ℕ} (h : ℕ) (e : Homometric (pixels shape m) (pixels shape n)) :
    total (fun i => if m.testBit i then incoming h i else 0) 72 *
      total (fun i => if m.testBit i then outgoing h i else 0) 72 =
    total (fun i => if n.testBit i then incoming h i else 0) 72 *
      total (fun i => if n.testBit i then outgoing h i else 0) 72 := by
  let D := lags (pixels shape m) ∪ lags (pixels shape n)
  have t (u : ℕ) (hd : lags (pixels shape u) ⊆ D) :
      total (fun i => if u.testBit i then incoming h i else 0) 72 *
        total (fun i => if u.testBit i then outgoing h i else 0) 72 =
      ∑ d ∈ D,correlation (pixels shape u) d * lagWeight h d := by
    change total _ shape.volume * total _ shape.volume = _
    rw [← pixels_sum,← pixels_sum,← totals_by_lag _ _ D hd,sum_product,sum_mul_sum]
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    exact factor_pair (inside _ _ hp) (inside _ _ hq) h
  rw [t m subset_union_left,t n subset_union_right]
  exact sum_congr rfl fun d _ => by rw [e d]

def fold (h m : ℕ) := ∑ i ∈ range 12, if m.testBit i then h^i else 0

theorem fold_one (m : ℕ) : fold 1 m = mass 12 m := by
  simp only [fold,mass_sum,unit,one_pow]

private theorem eval_binary (n m : ℕ) (hm : m < 2^n) :
    ∑ i ∈ range n,(if m.testBit i then 2^i else 0) = m := by
  induction n generalizing m with
  | zero => simp; symm; simpa using hm
  | succ n ih =>
    rw [sum_range_succ]
    by_cases h : m < 2^n
    · rw [ih m h,Nat.testBit_lt_two_pow h]
      simp
    have hl := Nat.mod_lt m (Nat.two_pow_pos n)
    have h1 : (∑ i ∈ range n,if m.testBit i then 2^i else 0) = m%2^n := by
      refine Eq.trans ?_ (ih _ hl)
      exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]
    rw [h1,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (not_lt.mp h) hm,
      if_pos rfl,Nat.mod_eq_sub_mod (not_lt.mp h),Nat.mod_eq_of_lt (by rw [pow_succ] at hm; omega)]
    omega

theorem fold_two {m : ℕ} (h : m < 4096) : fold 2 m = m := eval_binary 12 m h

theorem left (h m : ℕ) :
    total (fun i => if m.testBit i then incoming h i else 0) 72 =
      ∑ x ∈ range 6, X^x * fold h (strip m x) := by
  rw [total_sum,by_x]
  refine sum_congr rfl fun x hx => ?_
  rw [fold,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hx
  rw [strip_test _ _ (mem_range.mp hi),incoming,
    show (x+6*i)%6=x by omega,show (x+6*i)/6=i by omega,mul_ite,mul_zero]

theorem right (h m : ℕ) :
    total (fun i => if m.testBit i then outgoing h i else 0) 72 =
      ∑ x ∈ range 6, X^x * fold h (flip (strip m (5-x))) := by
  rw [total_sum,by_x]
  conv => rhs; rw [← sum_range_reflect]
  refine sum_congr rfl fun x hx => ?_
  have h' := mem_range.mp hx
  rw [fold,mul_sum,show 5-(6-1-x)=x by omega]
  conv => rhs; rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have h'' := mem_range.mp hi
  rw [flip_test _ (by omega),show 11-(12-1-i)=i by omega,strip_test _ _ h'',outgoing,
    show (x+6*i)%6=x by omega,show (x+6*i)/6=i by omega,mul_ite,mul_zero]

end Diffraction.Atlas.Case82

