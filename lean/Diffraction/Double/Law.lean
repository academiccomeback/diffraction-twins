import Diffraction.Double.Check
import Diffraction.Family.Construction
import Diffraction.Returns.Projection

set_option autoImplicit false
noncomputable section
namespace Diffraction.Double
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! The scalar measurement used as a separating test is derived from
the actual masks of Theorem 3, evaluated at x = 2 and y = 2^51. -/

def start (b : Bool) := if b then Family.B 3 3 else Family.A 3 3

def evaluate : XY →+* ℚ :=
  liftNCRingHom
    (liftNCRingHom (Int.castRingHom ℚ) (Returns.evalHom 51) (fun _ _ => Commute.all _ _))
    (Returns.evalHom 1) (fun _ _ => Commute.all _ _)

theorem evaluate_dot (x y c : ℤ) :
    evaluate (dot x y c) = (c:ℚ) * 2^(x+51*y) := by
  simp only [evaluate,dot,liftNCRingHom_single,Returns.evalHom,MonoidHom.coe_mk,
    OneHom.coe_mk,toAdd_ofAdd,one_mul,Int.coe_castRingHom,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
  ring

def measure (back : Bool) (p : XY) : ℚ :=
  if back then 2^433 * evaluate (turn p) else evaluate p

theorem measure_add (back : Bool) (p q : XY) :
    measure back (p+q) = measure back p + measure back q := by
  cases back <;> simp [measure,mul_add]

set_option maxRecDepth 12288 in
set_option maxHeartbeats 5000000 in
set_option exponentiation.threshold 1024 in
theorem clean_values (b back : Bool) :
    measure back (start b) = ((if back then rev b else fwd b : ℕ):ℚ) := by
  cases b <;> cases back <;>
    simp only [measure,start,Bool.false_eq_true,↓reduceIte,Family.A,Family.B,
      Family.comb,Family.stack,Repeater.wire,Repeater.gap,Repeater.p,
      Xcell,Ycell,map_add,map_mul,map_pow,map_sum,map_one,dot_turn,evaluate_dot] <;>
    norm_num [sum_range_succ,fwd,rev]

def cell (i : ℕ) : ℕ × ℕ := (i%26,i/26)
def one (i : ℕ) : Changes := if i < 234 then {cell i} else ∅

theorem rank_bound {i : ℕ} (h : i < 234) : rank i ≤ 433 := by unfold rank;omega

theorem coordinate_injective : Function.Injective cell := by
  intro i j e
  simp [cell] at e
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem slope_ok (b : Bool) {i : ℕ} (hi : i < 234) :
    slope b i = editSign (start b) (cell i) := by
  have e : (fwd b).testBit (rank i) = true ↔ Family.occupied (start b) (i%26) (i/26) := by
    cases b
    · change _ ↔ Family.occupied (Family.A 3 3) _ _
      rw [Family.board_A]
      have test : ∀ j ∈ range 234, (fwd false).testBit (rank j) = true ↔
          Repeater.live 3 3 (j%26) (j/26) := by unfold Repeater.live; decide +kernel
      exact test i (mem_range.mpr hi)
    · change _ ↔ Family.occupied (Family.B 3 3) _ _
      rw [Family.board_B]
      have test : ∀ j ∈ range 234, (fwd true).testBit (rank j) = true ↔
          Repeater.dead 3 3 (j%26) (j/26) := by unfold Repeater.dead; decide +kernel
      exact test i (mem_range.mpr hi)
  unfold Family.occupied at e
  simp only [slope,editSign,cell,e]
  split <;> simp_all only [↓reduceIte]

theorem one_value (b back : Bool) (i : ℕ) :
    measure back (delta (start b) (one i)) = (term b back i:ℚ) := by
  by_cases hi : i < 234
  · have := rank_bound hi
    simp only [one,term,if_pos hi,delta,sum_singleton,slope_ok b hi,cell]
    cases back
    · simp only [measure,Bool.false_eq_true,↓reduceIte,evaluate_dot,Int.cast_mul,Int.cast_pow,
        Int.cast_ofNat,rank]
      rw [← zpow_natCast]
      congr 2
    · simp only [measure,↓reduceIte,dot_turn,evaluate_dot,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
      rw [mul_left_comm,← zpow_natCast,← zpow_natCast,← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
      congr 2
      unfold rank at *
      omega
  · simp [one,term,hi,delta,measure]


def together (u : ℕ) := one (u%256) ∪ one (next u)

theorem one_ok (i : ℕ) : inside 26 9 (one i) ∧ (one i).card ≤ 1 := by
  by_cases h : i < 234
  · simp [inside,one,cell,h]; omega
  · simp [inside,one,h]

theorem disjoint_sites (u : ℕ) : Disjoint (one (u%256)) (one (next u)) := by
  by_cases h : next u < 234
  · have ne : u%256 ≠ next u := by unfold next at *; split at h <;> split <;> omega
    by_cases h' : u%256 < 234
    · simp [one,h,h',coordinate_injective.ne ne]
    · simp [one,h']
  · simp [one,h]

theorem together_ok (u : ℕ) : together u ∈ possible 26 9 2 := by
  obtain ⟨a,b⟩ := one_ok (u%256)
  obtain ⟨c,d⟩ := one_ok (next u)
  rw [possible_iff,together,card_union_of_disjoint (disjoint_sites u)]
  exact ⟨fun p h => (mem_union.mp h).elim (a p) (c p),by omega⟩

theorem value_ok (u : ℕ) (back : Bool) :
    measure back (editedMask (start (side u)) (together u)) = (value back u:ℚ) := by
  have e (p : XY) : delta p (together u) =
      delta p (one (u%256)) + delta p (one (next u)) := sum_union (disjoint_sites u)
  simp only [editedMask,e,measure_add,clean_values,one_value,value,Int.cast_add,Int.cast_natCast]
  ring


def residue (p : XY) : ℕ := ⌊(2:ℚ)^433 * evaluate (corr p)⌋.toNat % 18446744073709551557

theorem by_measure (p : XY) : (2:ℚ)^433 * evaluate (corr p) =
    measure false p * measure true p := by
  simp only [measure,Bool.false_eq_true,↓reduceIte,corr,map_mul]
  exact mul_left_comm _ _ _

theorem key_ok (u : ℕ) :
    residue (editedMask (start (side u)) (together u)) = key u := by
  rw [residue, by_measure, value_ok, value_ok, ← Int.cast_mul, Int.floor_intCast]
  rfl

theorem separated {p q : XY} (h : ∀ u v, intensity p u v = intensity q u v) :
    residue p = residue q := by rw [residue, residue, intensity_eq_iff.mp h]

end Diffraction.Double
