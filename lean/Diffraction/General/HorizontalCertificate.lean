import Diffraction.General.HorizontalSpecialization
import Mathlib.Data.Int.Interval

/-! A failure of horizontal expansion gives a binary obstruction with
at most one symbol per original input or output column. -/

set_option autoImplicit false
noncomputable section
namespace Diffraction.General.Horizontal
open Finset
variable {n : ℕ}

/-- A tagged exponent in the first input, second input or output. -/
abbrev Address := ℤ ⊕ ℤ ⊕ ℤ
abbrev Certificate := X₂ × X₂ × X₂

private def entries (u v w : XY) : Finset Address :=
  (Columns u).disjSum ((Columns v).disjSum (Columns w))

private def value (u v w : XY) : Address → Y
  | .inl i => u.coeff i
  | .inr (.inl i) => v.coeff i
  | .inr (.inr i) => w.coeff i

private def column (d : Word n) : Address → XY
  | .inl i => horizR d * AddMonoidAlgebra.single i 1
  | .inr (.inl i) => horiz d * AddMonoidAlgebra.single i 1
  | .inr (.inr i) => (-1 : XY) * AddMonoidAlgebra.single i 1

private theorem block_sum (q u : XY) :
    (∑ i ∈ Columns u, u.coeff i • (q * AddMonoidAlgebra.single i 1)) = q*u := by
  calc
    _ = q * (∑ i ∈ Columns u, AddMonoidAlgebra.single i (u.coeff i)) := by
      rw [mul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← mul_smul_comm, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    _ = _ := congrArg (q * ·) (AddMonoidAlgebra.sum_coeff_single u)

private theorem relation (d : Word n) (u v w : XY)
    (hw : horizR d*u + horiz d*v = w) :
    ∑ a ∈ entries u v w, value u v w a • column d a = 0 := by
  simp only [entries, sum_disjSum, column, value, block_sum, ← add_assoc, hw]
  ring

private theorem nonempty_values (u v w : XY) (h : u ≠ 0 ∨ v ≠ 0) :
    ∃ i ∈ entries u v w, value u v w i ≠ 0 := by
  have supp (p : XY) (hp : p ≠ 0) : (Columns p).Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun he => hp (AddMonoidAlgebra.ext he))
  rcases h with hu | hv
  · obtain ⟨i,hi⟩ := supp _ hu
    exact ⟨.inl i, inl_mem_disjSum.mpr hi, Finsupp.mem_support_iff.mp hi⟩
  · obtain ⟨i,hi⟩ := supp _ hv
    exact ⟨.inr (.inl i), inr_mem_disjSum.mpr (inl_mem_disjSum.mpr hi),
      Finsupp.mem_support_iff.mp hi⟩

def atom : Address → Certificate
  | .inl i => (AddMonoidAlgebra.single i 1, 0, 0)
  | .inr (.inl i) => (0, AddMonoidAlgebra.single i 1, 0)
  | .inr (.inr i) => (0, 0, AddMonoidAlgebra.single i 1)

private def coord (c : Certificate) : Address → ZMod 2
  | .inl i => c.1.coeff i
  | .inr (.inl i) => c.2.1.coeff i
  | .inr (.inr i) => c.2.2.coeff i

private theorem coord_atom (a b : Address) :
    coord (atom b) a = if b = a then 1 else 0 := by
  rcases a with (i | i | i) <;> rcases b with (j | j | j) <;>
    simp [coord, atom, Finsupp.single_apply]

private theorem sum_ne_zero {t : Finset Address} (ht : t.Nonempty) :
    ∑ a ∈ t, atom a ≠ 0 := by
  obtain ⟨a, ha⟩ := ht
  have hsum : coord (∑ b ∈ t, atom b) a = ∑ b ∈ t, coord (atom b) a := by
    rcases a with (i | i | i) <;>
      simp only [coord, Prod.fst_sum, Prod.snd_sum, AddMonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply]
  have hz : coord 0 a = 0 := by rcases a with (i | i | i) <;> simp [coord]
  intro h
  rw [h, hz] at hsum
  simp [coord_atom, ha] at hsum

def bad (c : Certificate) (d : Word n) : Prop :=
  (c.1 ≠ 0 ∨ c.2.1 ≠ 0) ∧ reduce (horizR d)*c.1 + reduce (horiz d)*c.2.1 = c.2.2

private theorem reduced_column (d : Word n) (a : Address) :
    reduce (column d a) =
      reduce (horizR d)*(atom a).1 + reduce (horiz d)*(atom a).2.1 - (atom a).2.2 := by
  rcases a with (i | i | i) <;>
    simp [column, atom, reduce, AddMonoidAlgebra.mapRingHom_single]

private theorem bad_of_relation (d : Word n) (t : Finset Address) (ht : t.Nonempty)
    (h : ∑ a ∈ t, reduce (column d a) = 0) : bad (∑ a ∈ t, atom a) d := by
  have he : reduce (horizR d)*(∑ a ∈ t, atom a).1 +
      reduce (horiz d)*(∑ a ∈ t, atom a).2.1 = (∑ a ∈ t, atom a).2.2 := by
    simp only [reduced_column, sum_sub_distrib, sum_add_distrib] at h
    simp only [Prod.fst_sum, Prod.snd_sum, mul_sum]
    exact sub_eq_zero.mp h
  refine ⟨?_,he⟩
  by_contra! h0
  have hw := he.symm
  rw [h0.1, h0.2, mul_zero, mul_zero, add_zero] at hw
  exact sum_ne_zero ht (Prod.ext h0.1 (Prod.ext h0.2 hw))

/-- The slots used by the two inputs and the longer output. -/
def alphabet (n : ℕ) : Finset Address :=
  let input := Icc (-11) (12*(n:ℤ)-1)
  input.disjSum (input.disjSum (Icc (-11) (24*(n:ℤ)-13)))

theorem alphabet_card (hn : 0 < n) : Fintype.card ↥(alphabet n) = 48*n + 21 := by
  refine (Fintype.card_coe (alphabet n)).trans ?_
  simp only [alphabet, card_disjSum, Int.card_Icc]
  omega

private theorem product_range (u : XY)
    (hu : ∀ i ∈ Columns u, -11 ≤ i ∧ i ≤ 12*(n:ℤ)-1)
    (f : Fin n → Fin n) (c : Fin n → Y) :
    Columns ((∑ i : Fin n, AddMonoidAlgebra.single (12*((f i).val:ℤ)) (c i))*u) ⊆
      Icc (-11) (24*(n:ℤ)-13) := by
  intro j hj
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hj)
  rw [AddMonoidAlgebra.coeff_sum] at ha
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (Finsupp.support_finsetSum ha)
  rw [AddMonoidAlgebra.coeff_single] at hi
  have hi' := mem_singleton.mp (Finsupp.support_single_subset hi)
  have hb' := hu b hb
  have hlt := (f i).isLt
  rw [mem_Icc]
  omega

private theorem entries_subset (d : Word n) (u v : XY)
    (hu : ∀ i ∈ Columns u, -11 ≤ i ∧ i ≤ 12*(n:ℤ)-1)
    (hv : ∀ i ∈ Columns v, -11 ≤ i ∧ i ≤ 12*(n:ℤ)-1) :
    entries u v (horizR d*u + horiz d*v) ⊆ alphabet n := by
  rintro (i | i | i) hi <;>
    simp only [entries, alphabet, inl_mem_disjSum, inr_mem_disjSum] at hi ⊢
  · exact mem_Icc.mpr (hu _ hi)
  · exact mem_Icc.mpr (hv _ hi)
  · unfold Columns at hi
    rw [AddMonoidAlgebra.coeff_add] at hi
    rcases mem_union.mp (Finsupp.support_add hi) with h | h
    · exact product_range u hu Fin.rev (fun j =>
        1 + if d j then AddMonoidAlgebra.single (-3) 1 else 0) h
    · exact product_range v hv id (fun j =>
        1 + if d j then AddMonoidAlgebra.single 3 1 else 0) h

def decode (n : ℕ) (a : alphabet n) : Certificate := atom a.val

/-- Every failure is witnessed by at most `25*k` symbols drawn from the
fixed alphabet, independently of the horizontal word. -/
theorem good_of_avoid {k : ℕ} {d : Word n}
    (avoid : ∀ l : Multiset ↥(alphabet n), l.card ≤ 25*k → ¬ bad (l.map (decode n)).sum d) :
    HGood k d := by
  intro u v hne short hu hv
  by_contra! small
  let w := horizR d*u + horiz d*v
  obtain ⟨t, ht, ht', hz⟩ := specialize_columns (entries u v w) (column d) (value u v w)
    (nonempty_values u v w hne) (relation d u v w rfl)
  have sub : t ⊆ alphabet n := ht.trans (entries_subset d u v hu hv)
  let embed : ↥t → ↥(alphabet n) := fun a => ⟨a.val, sub a.property⟩
  apply avoid (t.attach.val.map embed)
  · rw [Multiset.card_map, ← Finset.card_def, card_attach]
    refine (card_le_card ht).trans ?_
    simp only [entries, card_disjSum, w]
    omega
  · rw [Multiset.map_map, ← sum_eq_multiset_sum]
    change bad (∑ a ∈ t.attach, atom a.val) d
    rw [sum_attach]
    exact bad_of_relation d t ht' hz

end Diffraction.General.Horizontal
