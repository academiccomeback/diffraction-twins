import Diffraction.Recovery.VolumeSolution

/-!
# Conductivities and face weights

Each half-cell has resistance `1/(2a)` at conductivity `a`. At a shared
face these two resistances add. At an electrode there is only one.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Volume
open Finset

def face (a b : ℝ) := 2*a*b/(a+b)

theorem two_halves {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    face a b * (1/(2*a) + 1/(2*b)) = 1 := by
  unfold face
  field_simp
  ring

theorem electrode {a : ℝ} (ha : 0 < a) : (2*a)*(1/(2*a)) = 1 := by field_simp

theorem face_lower {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ face a b := by
  have ha' := hc.trans_le ha
  have hb' := hc.trans_le hb
  apply (le_div_iff₀ (by positivity : 0 < a+b)).mpr
  nlinarith [mul_le_mul_of_nonneg_right ha hb'.le,mul_le_mul_of_nonneg_right hb ha'.le]

def network (w h : ℕ) (σ : Sheet) : Grid where
  w := w
  h := h
  x j k :=
    if k = 0 then 2*σ 0 j else if k = w then 2*σ (k-1) j
    else face (σ (k-1) j) (σ k j)
  y i k :=
    if k = 0 ∨ k = h then 0 else face (σ i (k-1)) (σ i k)

variable {w h : ℕ} {σ : Sheet} {c : ℝ}

theorem network_valid (hw : 0 < w) (hc : 0 < c) (hs : ∀ i j, c ≤ σ i j) :
    (network w h σ).Valid c := by
  refine ⟨hw,hc,?_,?_,?_,?_⟩
  · intro j _ k _
    simp only [network]
    split_ifs
    · linarith [hs 0 j]
    · linarith [hs (k-1) j]
    exact face_lower hc (hs _ _) (hs _ _)
  · intro i _ k _
    simp only [network]
    split_ifs
    · exact le_rfl
    exact hc.le.trans (face_lower hc (hs _ _) (hs _ _))
  · intro i _
    simp [network]
  intro i _
  simp [network]

theorem insulated_column (w h : ℕ) (σ : Sheet) (i : ℕ) (x : ℝ) {k : ℕ} (hk : k ≤ h) :
    flow h 0 ((network w h σ).y i) (fun _ => x) k = 0 := by
  simp only [flow,network]
  split_ifs with h'
  · exact zero_mul _
  have hp : 0 < k := by omega
  have hlt : k < h := by omega
  rw [grad,internal hlt, voltage,if_neg hp.ne',if_neg (by omega),sub_self,mul_zero]

/-- A field constant in each column and carrying constant horizontal
current along each row solves the exact finite problem. -/
theorem constant_column (hv : (network w h σ).Valid c) (u I : Line)
    (hx : ∀ j < h, ∀ k ≤ w, flow w 1 ((network w h σ).x j) u k = I j) :
    (network w h σ).conductance = ∑ j ∈ range h, I j := by
  let v : Sheet := fun i _ => u i
  have hu : (network w h σ).harmonic v := by
    intro i hi j hj
    change i < w at hi
    change j < h at hj
    change balance w 1 ((network w h σ).x j) u i +
      balance h 0 ((network w h σ).y i) (fun _ => u i) j = 0
    rw [balance,balance,hx j hj i hi.le,hx j hj (i+1) hi,
      insulated_column _ _ _ _ _ hj.le,insulated_column _ _ _ _ _ hj]
    ring
  obtain ⟨he,_,hr⟩ := hv.exact hu
  rw [he,hr]
  exact sum_congr rfl fun j hj => hx j (mem_range.mp hj) w le_rfl

end Diffraction.Volume

