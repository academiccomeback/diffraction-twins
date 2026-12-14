import Diffraction.Margin.Labels

set_option autoImplicit false
noncomputable section
namespace Diffraction.Margin
open Returns General AddMonoidAlgebra Finset
open scoped Pointwise


/-! # Verification of the sorted projections

Each successful leaf yields a finite subset of the permitted full
histograms. Equal projections are checked pairwise. The interval bounds
ensure that a group cannot straddle two leaves. The count then forces
the subset to exhaust the allowed class. -/

variable {r m d mask n u lo hi : ℕ}

theorem score_comm (x y : ℕ) : score x y = score y x := by
  simp only [score,Nat.xor_comm x y]

theorem score_self (x : ℕ) : score x x = 0 := by simp [score]

def Apart (d mask : ℕ) (F : Finset ℕ) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → x &&& mask = y &&& mask → d ≤ score x y

structure Block (r m d mask n lo hi : ℕ) (F : Finset ℕ) : Prop where
  inside : F ⊆ data r m
  count : F.card = n
  bounds : ∀ y ∈ F, lo ≤ y &&& mask ∧ y &&& mask < hi
  pairs : Apart d mask F

theorem scan_sound (hr : r=1 ∨ r=3) (hd : 0 < d)
    (h : scan r m d mask n u lo hi = true) :
    ∃ F, Block r m d mask n lo hi F ∧
      ∀ z, z &&& mask ≤ lo → ahead r m d mask z n u = true →
        ∀ y ∈ F, z &&& mask = y &&& mask → d ≤ score z y := by
  induction n generalizing u lo with
  | zero =>
    exact ⟨∅,⟨empty_subset _,rfl,by simp,by simp [Apart]⟩,by simp⟩
  | succ n ih =>
    let x := photo r m u
    rw [scan] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨low,high⟩,passed⟩,tailS⟩ := h
    obtain ⟨F,f,ok⟩ := ih tailS
    have first := ok x le_rfl passed
    have fresh : x ∉ F := by
      intro hx
      have b := first x hx rfl
      rw [score_self] at b
      exact hd.not_ge b
    refine ⟨insert x F,⟨insert_subset (in_data hr m u) f.inside,
      by rw [card_insert_of_notMem fresh,f.count],?_,?_⟩,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy'
      · exact ⟨low,high⟩
      exact ⟨low.trans (f.bounds _ hy').1,(f.bounds _ hy').2⟩
    · intro a ha b hb ne eq
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact (ne rfl).elim
      · exact first b hb eq
      · rw [score_comm]
        exact first a ha eq.symm
      exact f.pairs a ha b hb ne eq
    · intro z hz az y hy zy
      have zle : z &&& mask ≤ x &&& mask := hz.trans low
      have zx : z &&& mask = x &&& mask := by
        apply le_antisymm zle
        rw [zy]
        rcases mem_insert.mp hy with e|e
        · rw [e]
        exact (f.bounds y e).1
      rw [ahead,if_pos zx,Bool.and_eq_true,decide_eq_true_eq] at az
      rcases mem_insert.mp hy with e|e
      · rw [e]
        exact az.1
      exact ok z zle az.2 y e zy

theorem survey_sound (hr : r=1 ∨ r=3) (hd : 0 < d) (h : Survey r m d mask n lo hi) :
    lo ≤ hi ∧ ∃ F, Block r m d mask n lo hi F := by
  induction h with
  | @leaf l h n u t =>
    have le : l ≤ h := by
      cases n with
      | zero => simpa [scan] using t
      | succ n =>
        simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at t
        exact (t.1.1.1.trans t.1.1.2.le)
    obtain ⟨F,b,_⟩ := scan_sound hr hd t
    exact ⟨le,F,b⟩
  | @merge a b l mid h _ _ ih ig =>
    obtain ⟨lm,A,f⟩ := ih
    obtain ⟨mh,B,g⟩ := ig
    have dis : Disjoint A B :=
      disjoint_left.mpr fun x ha hb => (f.bounds x ha).2.not_ge (g.bounds x hb).1
    refine ⟨lm.trans mh,A ∪ B,⟨union_subset f.inside g.inside,
      by rw [card_union_of_disjoint dis,f.count,g.count],?_,?_⟩⟩
    · intro y hy
      rcases mem_union.mp hy with x|x
      · exact ⟨(f.bounds y x).1,(f.bounds y x).2.trans_le mh⟩
      exact ⟨lm.trans (g.bounds y x).1,(g.bounds y x).2⟩
    · intro x hx y hy ne eq
      rcases mem_union.mp hx with xa|xb <;> rcases mem_union.mp hy with ya|yb
      · exact f.pairs _ xa _ ya ne eq
      · exact False.elim ((lt_of_lt_of_le (f.bounds x xa).2 (g.bounds y yb).1).ne eq)
      · exact False.elim ((lt_of_lt_of_le (f.bounds y ya).2 (g.bounds x xb).1).ne eq.symm)
      exact g.pairs _ xb _ yb ne eq

theorem survey_exhausts (hr : r=1 ∨ r=3) (hd : 0 < d) (bound : (data r m).card ≤ n)
    (h : Survey r m d mask n lo hi) : Apart d mask (data r m) := by
  obtain ⟨_,F,f⟩ := survey_sound hr hd h
  have eq := eq_of_subset_of_card_le f.inside (bound.trans f.count.ge)
  rw [← eq]
  exact f.pairs

end Diffraction.Margin
