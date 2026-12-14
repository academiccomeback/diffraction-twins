import Diffraction.Enumeration.Sections

/-! Exact integer tests for pruning. Knowing k boundary bands of both
parity factors fixes k boundary bands of the output masks. These suffice
to compute every integer autocorrelation count at separation ≥ L−k. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Finset MvPolynomial Routing
variable {ι R : Type*} [CommSemiring R] {i : ι} {k : ℕ} {d u v : Index ι}
  {P Q U V U' V' : Poly ι R}

def PrefixEq (i : ι) (k : ℕ) (P Q : Poly ι R) : Prop :=
  ∀ z : Index ι, z i < k → coeff z P = coeff z Q

def Bands (d : Index ι) (i : ι) (k : ℕ) (P Q : Poly ι R) : Prop :=
  PrefixEq i k P Q ∧ PrefixEq i k (rev d P) (rev d Q)

theorem PrefixEq.mul (h : PrefixEq i k U U') (g : PrefixEq i k V V') :
    PrefixEq i k (U*V) (U'*V') := by
  classical
  intro z hz
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro p hp
  have e := DFunLike.congr_fun (mem_antidiagonal.mp hp) i
  rw [Finsupp.add_apply] at e
  rw [h _ (by omega : p.1 i < k),g _ (by omega : p.2 i < k)]

theorem Bands.mul (h : Bands u i k U U') (g : Bands v i k V V')
    (hu : Fits u U) (hu' : Fits u U') (hv : Fits v V) (hv' : Fits v V') :
    Bands (u+v) i k (U*V) (U'*V') := by
  exact ⟨h.1.mul g.1,by rw [rev_mul hu hv,rev_mul hu' hv']; exact h.2.mul g.2⟩

theorem Bands.flip (h : Bands u i k U U') (hu : Fits u U) (hu' : Fits u U') :
    Bands u i k (rev u U) (rev u U') := by
  exact ⟨h.2,by rw [rev_rev hu,rev_rev hu']; exact h.1⟩

theorem Bands.outputs {P' Q' : Poly ι R} (f : Factors d P Q u v U V)
    (g : Factors d P' Q' u v U' V') (h : Bands u i k U U') (e : Bands v i k V V') :
    Bands d i k P P' ∧ Bands d i k Q Q' := by
  rw [← f.split,f.first,g.first,f.second,g.second]
  exact ⟨h.mul e f.fitU g.fitU f.fitV g.fitV,
    h.mul (e.flip f.fitV g.fitV) f.fitU g.fitU (fits_rev v V) (fits_rev v V')⟩

variable [Fintype ι] [DecidableEq ι] {w t : Point ι} {A B : Routing.Mask ι}

/-- Binary coefficients can be lifted without loss after XOR convolution. -/
theorem prefix_integer (ha : A ⊆ box w) (hb : B ⊆ box w)
    (h : PrefixEq i k (code Bit A) (code Bit B)) :
    PrefixEq i k (code ℤ A) (code ℤ B) := by
  intro z hz
  have e := h z hz
  rw [coeff_code _ ha,coeff_code _ hb] at e ⊢
  split_ifs at * <;> simp_all only [zero_ne_one,one_ne_zero]

theorem bands_integer (ha : A ⊆ box w) (hb : B ⊆ box w)
    (h : Bands (cap w) i k (code Bit A) (code Bit B)) :
    Bands (cap w) i k (code ℤ A) (code ℤ B) := by
  have r := h.2
  rw [← code_inverted _ ha,← code_inverted _ hb] at r
  refine ⟨prefix_integer ha hb h.1,?_⟩
  rw [← code_inverted _ ha,← code_inverted _ hb]
  exact prefix_integer (inverted_inside ha) (inverted_inside hb) r

omit [DecidableEq ι] in
theorem correlation_neg (A : Routing.Mask ι) (t : Point ι) :
    correlation A (-t) = correlation A t := by
  unfold correlation
  refine card_bij' (fun z _ => z.swap) (fun z _ => z.swap) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · intro z hz
    obtain ⟨h,e⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,
      by simpa only [neg_neg,neg_sub,Prod.fst_swap,Prod.snd_swap] using congrArg Neg.neg e⟩
  · intro z hz
    obtain ⟨h,e⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,by rw [e,neg_sub]; rfl⟩

def lagIndex (w t : Point ι) := index (fun i => w i-1+t i)

theorem read_lag (ha : A ⊆ box w) (valid : ∀ j, 0 ≤ w j-1+t j) :
    coeff (lagIndex w t) (code ℤ A * rev (cap w) (code ℤ A)) = (correlation A t : ℤ) := by
  rw [correlation,card_filter,Nat.cast_sum,sum_product,code,map_sum,sum_mul,coeff_sum]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum,coeff_sum]
  apply sum_congr rfl
  intro q hq
  have eq : index p + (cap w-index q) = lagIndex w t ↔ t = p-q := by
    constructor
    · intro e
      funext j
      have ej := DFunLike.congr_fun e j
      have := valid j
      have := mem_box.mp (ha hp) j
      have := mem_box.mp (ha hq) j
      simp only [lagIndex,Finsupp.add_apply,Finsupp.tsub_apply,index_apply,cap_apply] at ej
      rw [Pi.sub_apply]
      omega
    · rintro rfl
      ext j
      have := mem_box.mp (ha hp) j
      have := mem_box.mp (ha hq) j
      simp only [lagIndex,Finsupp.add_apply,Finsupp.tsub_apply,index_apply,cap_apply,Pi.sub_apply]
      omega
  rw [rev_term,monomial_mul,coeff_monomial]
  simp only [eq,one_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem invalid_lag (ha : A ⊆ box w) (bad : ¬ ∀ j, 0 ≤ w j-1+t j) :
    correlation A t = 0 := by
  rw [correlation,card_eq_zero,filter_eq_empty_iff]
  intro z hz e
  obtain ⟨hp,hq⟩ := mem_product.mp hz
  apply bad
  intro j
  have := mem_box.mp (ha hp) j
  have := mem_box.mp (ha hq) j
  rw [e,Pi.sub_apply]
  omega

theorem homometric_of_product (ha : A ⊆ box w) (hb : B ⊆ box w)
    (eq : code ℤ A * rev (cap w) (code ℤ A) = code ℤ B * rev (cap w) (code ℤ B)) :
    Homometric A B := by
  intro t
  by_cases valid : ∀ j, 0 ≤ w j-1+t j
  · apply Int.ofNat_inj.mp
    rw [← read_lag ha valid, ← read_lag hb valid,eq]
  · rw [invalid_lag ha valid,invalid_lag hb valid]

theorem Grouped.homometric (ha : A ⊆ box w) (hb : B ⊆ box w) {s : Finset ι}
    (h : Grouped (cap w) s (code ℤ A) (code ℤ B)) (z : Index ι) :
    Homometric (A.filter (fun p => On s z (index p))) (B.filter (fun p => On s z (index p))) := by
  have eq := h.correlations z
  rw [slice_code,slice_code] at eq
  exact homometric_of_product ((filter_subset _ _).trans ha) ((filter_subset _ _).trans hb) eq

private theorem low_lag (ha : A ⊆ box w) (hb : B ⊆ box w)
    (h : Bands (cap w) i k (code Bit A) (code Bit B)) (low : t i ≤ (k:ℤ) - w i) :
    correlation A t = correlation B t := by
  by_cases valid : ∀ j, 0 ≤ w j-1+t j
  · have h' := bands_integer ha hb h
    apply Int.ofNat_inj.mp
    rw [← read_lag ha valid,← read_lag hb valid]
    apply h'.1.mul h'.2
    rw [lagIndex,index_apply]
    have := valid i
    omega
  · rw [invalid_lag ha valid,invalid_lag hb valid]

/-- Disagreement at a fixed lag cannot be repaired by assigning inner bits. -/
theorem fixed_lag (ha : A ⊆ box w) (hb : B ⊆ box w)
    (h : Bands (cap w) i k (code Bit A) (code Bit B)) (high : w i - k ≤ |t i|) :
    correlation A t = correlation B t := by
  by_cases sign : t i ≤ 0
  · rw [abs_of_nonpos sign] at high
    exact low_lag ha hb h (by omega)
  · rw [abs_of_pos (by omega : 0 < t i)] at high
    rw [← correlation_neg A t,← correlation_neg B t]
    exact low_lag ha hb h (by rw [Pi.neg_apply]; omega)

end Diffraction.Enumeration
