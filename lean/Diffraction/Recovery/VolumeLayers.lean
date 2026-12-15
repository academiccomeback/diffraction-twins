import Diffraction.Recovery.VolumeModel

/-!
# Exact finite volume controls

Perpendicular layers add their resistances. Parallel layers add their
conductances. The three exact control values below use the grids and
conductivities in the numerical comparison.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Volume
open Finset

def resistance (s : Line) (w : ℕ) := ∑ i ∈ range w, 1/s i

def profile (s : Line) (w : ℕ) (i : ℕ) :=
  (resistance s i + 1/(2*s i)) / resistance s w

variable {w h i j k : ℕ} {s : Line} {a c : ℝ} {σ : Sheet}

theorem resistance_pos (hw : 0 < w) (hs : ∀ i, 0 < s i) : 0 < resistance s w := by
  exact sum_pos (fun i _ => one_div_pos.mpr (hs i)) (nonempty_range_iff.mpr hw.ne')

theorem resistance_succ (s : Line) (i : ℕ) :
    resistance s (i+1) = resistance s i + 1/s i := sum_range_succ _ _

theorem profile_flow (h : ℕ) (hw : 0 < w) (hs : ∀ i, 0 < σ i j) (hk : k ≤ w) :
    flow w 1 ((network w h σ).x j) (profile (row σ j) w) k =
      1 / resistance (row σ j) w := by
  have hr := resistance_pos hw (s := row σ j) hs
  cases k with
  | zero =>
    rw [flow,grad,internal hw,first,sub_zero]
    simp only [network,if_true,profile,resistance,row,sum_range_zero,zero_add]
    have ht := hs 0
    field_simp
  | succ k =>
    rw [flow,grad,internal (show k < w from hk)]
    rcases hk.eq_or_lt with hw' | hk'
    · subst w
      rw [last]
      simp only [network, Nat.succ_ne_zero,if_false,if_true,Nat.add_sub_cancel,profile]
      rw [resistance_succ] at hr ⊢
      have ht := hs k
      change 0 < resistance (row σ j) k + 1/σ k j at hr
      change 2*σ k j * (1 - (resistance (row σ j) k + 1/(2*σ k j)) /
        (resistance (row σ j) k + 1/σ k j)) = _
      have hn : 0 ≤ resistance (row σ j) k :=
        sum_nonneg fun i _ => (one_div_pos.mpr (hs i)).le
      simp only [row]
      field_simp
      ring
    rw [internal hk']
    simp only [network,Nat.succ_ne_zero,if_false,if_neg hk'.ne,Nat.add_sub_cancel,
      profile,resistance_succ, row]
    have hk₀ := hs k
    have hk₁ := hs (k+1)
    
    unfold face
    field_simp
    ring

theorem series (h : ℕ) (hw : 0 < w) (hc : 0 < c) (hs : ∀ i, c ≤ s i) :
    (network w h (fun i _ => s i)).conductance = (h:ℝ) / resistance s w := by
  let σ : Sheet := fun i _ => s i
  have hv := network_valid (h := h) (σ := σ) hw hc (fun i _ => hs i)
  have eq := constant_column hv (profile s w) (fun _ => 1 / resistance s w)
    (fun j _ k hk => profile_flow (σ := σ) (j := j) h hw (fun i => hc.trans_le (hs i)) hk)
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_one_div] using eq

theorem profile_const (w : ℕ) (ha : 0 < a) :
    profile (fun _ => a) w = fun i : ℕ => ((i:ℝ)+1/2)/w := by
  funext i
  simp only [profile,resistance,sum_const,card_range,nsmul_eq_mul,mul_one_div]
  rw [div_div_eq_mul_div]
  congr 1
  field_simp

theorem parallel (h : ℕ) (hw : 0 < w) (hc : 0 < c) (hs : ∀ j, c ≤ s j) :
    (network w h (fun _ j => s j)).conductance = (∑ j ∈ range h,s j) / w := by
  let σ : Sheet := fun _ j => s j
  have hv := network_valid (h := h) (σ := σ) hw hc (fun _ j => hs j)
  rw [sum_div]
  apply constant_column hv (fun i : ℕ => ((i:ℝ)+1/2)/w)
  intro j _ k hk
  have hp := hc.trans_le (hs j)
  have he := profile_flow (σ := σ) (j := j) h hw (fun _ => hp) hk
  change flow w 1 ((network w h σ).x j) (profile (fun _ => s j) w) k =
    1 / resistance (fun _ => s j) w at he
  rw [profile_const w hp] at he
  simpa only [resistance,sum_const,card_range,nsmul_eq_mul,mul_one_div,div_div_eq_mul_div,
    one_mul] using he

theorem homogeneous (h : ℕ) (hw : 0 < w) (ha : 0 < a) :
    (network w h (fun _ _ => a)).conductance = (h:ℝ)*a / w := by
  simpa only [sum_const,card_range,nsmul_eq_mul] using
    parallel (s := fun _ => a) h hw ha (fun _ => le_rfl)

def series_control (i : ℕ) : ℝ :=
  if i=0 then 1 else if i=1 then 0.05 else if i=2 then 0.5 else 0.02

def parallel_control (j : ℕ) : ℝ :=
  if j=0 then 1 else if j=1 then 0.003 else if j=2 then 0.7 else 0.2

theorem controls :
    (network 17 9 (fun _ _ => 0.08)).conductance = 0.08*9/17 ∧
    (network 4 5 (fun i _ => series_control i)).conductance = 5/(1+20+2+50) ∧
    (network 9 4 (fun _ j => parallel_control j)).conductance = (1+0.003+0.7+0.2)/9 := by
  rw [homogeneous _ (by decide) (by norm_num),
    series _ (by decide) (by norm_num : (0:ℝ)<0.02)
      (by intro i; unfold series_control; split_ifs <;> norm_num),
    parallel _ (by decide) (by norm_num : (0:ℝ)<0.003)
      (by intro j; unfold parallel_control; split_ifs <;> norm_num)]
  norm_num [resistance,series_control,parallel_control,sum_range_succ]

end Diffraction.Volume

