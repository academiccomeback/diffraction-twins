import Diffraction.Family.Projection
import Diffraction.General.HorizontalSpecialization

/-! Parity obstruction for three-row columns. The extreme lag between
the first and the last odd columns survives in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family.Three
open General General.Horizontal Finset AddMonoidAlgebra
variable {w : ℕ} {p q : XY}

private def rev₂ : X₂ →+* X₂ :=
  mapDomainRingHom (ZMod 2) (AddEquiv.neg ℤ).toAddMonoidHom

private theorem rev₂_at (f : X₂) (x : ℤ) : (rev₂ f).coeff x = f.coeff (-x) :=
  coeff_neg_dom _ _

private theorem residue_rev (f : Y) : residue (revY f) = residue f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | single x z =>
    simp only [revY_single,residue,liftNCRingHom_single,MonoidHom.one_apply]

private theorem reduce_corr (p : XY) : reduce (corr p) = reduce p * rev₂ (reduce p) := by
  have h : reduce (turn p) = rev₂ (reduce p) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [rev₂_at]
    simp only [reduce,coeff_mapRingHom,turn_coeff,residue_rev]
  rw [corr,map_mul,h]

private theorem flip_mem {f : X₂} {x : ℤ} :
    x ∈ (rev₂ f).coeff.support ↔ -x ∈ f.coeff.support := by
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, rev₂_at]

private theorem extreme_lag (f : X₂) (hf : 1 < f.coeff.support.card) :
    ∃ i ∈ (f * rev₂ f).coeff.support, i ≠ 0 := by
  let S := f.coeff.support
  have ne : S.Nonempty := card_pos.mp (lt_trans Nat.zero_lt_one hf)
  let a := S.max' ne
  let b := S.min' ne
  have ha (i) (hi : i ∈ S) : i ≤ a := le_max' _ _ hi
  have hb (i) (hi : i ∈ S) : b ≤ i := min'_le _ _ hi
  have ab : a ≠ b := by
    obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hf
    have := ha i hi
    have := hb i hi
    have := ha j hj
    have := hb j hj
    omega
  have unique : UniqueAdd f.coeff.support (rev₂ f).coeff.support a (-b) := by
    intro i j hi hj he
    have := ha i hi
    have := hb (-j) (flip_mem.mp hj)
    omega
  refine ⟨a+ -b,?_,by omega⟩
  rw [Finsupp.mem_support_iff,coeff_mul_add_of_uniqueAdd unique,rev₂_at,neg_neg]
  exact mul_ne_zero (Finsupp.mem_support_iff.mp (S.max'_mem ne))
    (Finsupp.mem_support_iff.mp (S.min'_mem ne))

/-- The number of odd columns is the size of the support after setting
the vertical variable to 1 and reducing modulo 2. -/
def oddCount (p : XY) : ℤ := (reduce p).coeff.support.card

theorem parity_obstruction (eq : corr p = corr q) (many : 2 ≤ oddCount p) :
    2 ≤ oddCount q := by
  unfold oddCount at many ⊢
  obtain ⟨i,hi,hne⟩ := extreme_lag (reduce p) (by omega)
  rw [← reduce_corr, eq, reduce_corr] at hi
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (support_coeff_mul_subset _ _ hi)
  have := one_lt_card.mpr ⟨x,hx,-y,flip_mem.mp hy,by omega⟩
  omega

theorem odd_sum (hp : InBox w 3 p) :
    oddCount p = ∑ i ∈ range w, flag (residue (p.coeff i) ≠ 0) := by
  let S := (reduce p).coeff.support
  have mem (i : ℤ) : i ∈ S ↔ residue (p.coeff i) ≠ 0 := by
    simp only [S,reduce,Finsupp.mem_support_iff,coeff_mapRingHom]
  have bounds (i) (hi : i ∈ S) : 0 ≤ i ∧ i < w :=
    col_bound hp i (Finsupp.mem_support_iff.mpr (ne_zero_of_map ((mem i).mp hi)))
  calc
    _ = ∑ _ ∈ S, (1:ℤ) := by simp [S,oddCount]
    _ = ∑ i ∈ S, flag (residue (p.coeff i) ≠ 0) :=
      sum_congr rfl (fun i hi => (flag_true ((mem i).mp hi)).symm)
    _ = _ := sum_nats _ _ bounds (fun i hi => flag_false (mt (mem i).mpr hi))

theorem odd_triple {a b c : ℤ} (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    flag (residue (triple a b c) ≠ 0) =
      a+b+c - 2*(b*(a+c) + a*c) + 4*(a*b*c) := by
  have char : (1:ZMod 2) + 1 = 0 := by decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp only [triple,map_add,single_zero,map_zero,residue_monomial,add_zero,zero_add,char] <;>
    norm_num [flag]

end Diffraction.Family.Three
