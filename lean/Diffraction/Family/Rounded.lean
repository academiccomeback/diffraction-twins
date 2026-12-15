import Diffraction.Family.Width

/-! Exact ceilings in the lower-bound row of the finite width table. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family

def rounded (g : ℕ) : ℕ := ⌈4*(g:ℝ)+2+Real.sqrt (8*(g:ℝ)*(g+1))⌉₊

theorem rounded_le (g : ℕ) (hg : 0 < g) : rounded g ≤ W g :=
  Nat.ceil_le.mpr (theorem5 g hg).1

private theorem rounded_eq {g n : ℕ} (hn : n ≠ 0) (le : 4*g+2 ≤ n-1)
    (lo : (n-1-(4*g+2))^2 < 8*g*(g+1)) (hi : 8*g*(g+1) ≤ (n-(4*g+2))^2) :
    rounded g = n := by
  have a : 4*(g:ℝ)+2 ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast le
  have b : 4*(g:ℝ)+2 ≤ (n:ℝ) := by exact_mod_cast (show 4*g+2 ≤ n by omega)
  rw [rounded,Nat.ceil_eq_iff hn,← sub_lt_iff_lt_add',← le_sub_iff_add_le']
  constructor
  · apply (Real.lt_sqrt (sub_nonneg.mpr a)).mpr
    rw [show ((n-1:ℕ):ℝ)-(4*g+2) = ((n-1-(4*g+2):ℕ):ℝ) by rw [Nat.cast_sub le]; norm_num]
    exact_mod_cast lo
  · apply Real.sqrt_le_iff.mpr
    refine ⟨sub_nonneg.mpr b,?_⟩
    rw [show (n:ℝ)-(4*g+2) = ((n-(4*g+2):ℕ):ℝ) by
      rw [Nat.cast_sub (show 4*g+2 ≤ n by omega)]; norm_num]
    exact_mod_cast hi

theorem rounded_table :
    [rounded 1,rounded 2,rounded 3,rounded 4,rounded 5,rounded 6,rounded 7,
      rounded 8,rounded 9,rounded 10,rounded 11] = [10,17,24,31,38,45,52,58,65,72,79] := by
  simp only [List.cons.injEq]
  repeat' first | exact rounded_eq (by decide) (by decide) (by decide) (by decide) | constructor

end Diffraction.Family
