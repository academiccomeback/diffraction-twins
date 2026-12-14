import Diffraction.Recovery.MeshSegment

/-!
# Traces and boundary values on subdivided lines

We apply the same one-dimensional gluing argument in both directions.
The two endpoints of the entire line remain fixed under both operations.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Mesh
open MeasureTheory Finset

variable {m n i a : ℕ} {F D : ℕ → ℝ → ℝ}

theorem block_lt (hi : i < n) (ha : a < m) : i*m+a < n*m := by
  have h := Nat.mul_le_mul_right m hi
  rw [Nat.succ_mul] at h
  omega

theorem block_div (i : ℕ) (ha : a < m) : (i*m+a)/m = i := by
  rw [Nat.mul_comm i, Nat.mul_add_div (by omega),Nat.div_eq_of_lt ha,Nat.add_zero]

theorem block_mod (i : ℕ) (ha : a < m) : (i*m+a)%m = a := by
  rw [Nat.mul_comm i, Nat.mul_add_mod,Nat.mod_eq_of_lt ha]

theorem block_end (hm : 0 < m) (i : ℕ) : i*m+(m-1)+1 = (i+1)*m := by
  rw [Nat.succ_mul]
  omega

theorem last_index (hm : 0 < m) (hn : 0 < n) : n*m-1 = (n-1)*m+(m-1) := by
  have h := block_end hm (n-1)
  rw [Nat.sub_add_cancel hn] at h
  omega

def cutValue (m : ℕ) (F : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) :=
  F (k/m) (zoom m (k%m) t)

def joinValue (m : ℕ) (F : ℕ → ℝ → ℝ) (i : ℕ) (t : ℝ) :=
  F (i*m+idx m t) (loc m t)

theorem cut_match (hm : 0 < m) (he : ∀ i, i+1 < n → F i 1 = F (i+1) 0)
    (k : ℕ) (hk : k+1 < n*m) : cutValue m F k 1 = cutValue m F (k+1) 0 := by
  let i := k/m
  let a := k%m
  have h : k = i*m+a := (Nat.div_add_mod' k m).symm
  have ha : a < m := Nat.mod_lt k hm
  rw [h] at hk ⊢
  unfold cutValue
  rw [block_div i ha,block_mod i ha]
  by_cases ha' : a+1 < m
  · rw [Nat.add_assoc,block_div i ha',block_mod i ha',zoom_adjacent]
  have e : a = m-1 := by omega
  rw [e,block_end hm] at hk ⊢
  have hi := (Nat.mul_lt_mul_right hm).mp hk
  have hd : ((i+1)*m)/m = i+1 := by simpa using block_div (i+1) hm
  have hr : ((i+1)*m)%m = 0 := by simp
  rw [zoom_end hm,hd,hr,zoom_zero,he i hi]

theorem cut_left (m : ℕ) (F : ℕ → ℝ → ℝ) : cutValue m F 0 0 = F 0 0 := by
  simp [cutValue,zoom_zero]

theorem cut_right (hm : 0 < m) (hn : 0 < n) (F : ℕ → ℝ → ℝ) :
    cutValue m F (n*m-1) 1 = F (n-1) 1 := by
  have h : m-1 < m := by omega
  rw [cutValue,last_index hm hn,block_div _ h,block_mod _ h,zoom_end hm]

theorem join_match (hm : 0 < m) (he : ∀ k, k+1 < n*m → F k 1 = F (k+1) 0)
    (i : ℕ) (hi : i+1 < n) : joinValue m F i 1 = joinValue m F (i+1) 0 := by
  have hk : i*m+(m-1)+1 < n*m := by
    rw [block_end hm]
    exact Nat.mul_lt_mul_of_pos_right hi hm
  rw [joinValue,joinValue,idx_zero,idx_one,loc_zero,loc_one hm,he _ hk,block_end hm]
  simp

theorem join_left (m : ℕ) (F : ℕ → ℝ → ℝ) : joinValue m F 0 0 = F 0 0 := by
  simp [joinValue,idx_zero,loc_zero]

theorem join_right (hm : 0 < m) (hn : 0 < n) (F : ℕ → ℝ → ℝ) :
    joinValue m F (n-1) 1 = F (n*m-1) 1 := by
  rw [joinValue,last_index hm hn,idx_one,loc_one hm]

theorem join_along (hm : 0 < m) (hf : ∀ k < n*m, Along (F k) (D k))
    (he : ∀ k, k+1 < n*m → F k 1 = F (k+1) 0)
    (i : ℕ) (hi : i < n) :
    Along (joinValue m F i) (fun t => m*joinValue m D i t) := by
  exact glue_along hm (F := fun a => F (i*m+a)) (D := fun a => D (i*m+a))
    (fun a ha => hf _ (block_lt hi ha)) fun a ha =>
      he (i*m+a) (show i*m+a.succ < n*m from block_lt hi ha)

def cut (m : ℕ) (u : Potential) : Potential where
  value i j z := u.value (i/m) (j/m) (patch m (i%m) (j%m) z)
  dx i j z := u.dx (i/m) (j/m) (patch m (i%m) (j%m) z) / m
  dy i j z := u.dy (i/m) (j/m) (patch m (i%m) (j%m) z) / m

def join (m : ℕ) (u : Potential) : Potential where
  value i j z := u.value (i*m+idx m z.1) (j*m+idx m z.2) (loc m z.1,loc m z.2)
  dx i j z := m * u.dx (i*m+idx m z.1) (j*m+idx m z.2) (loc m z.1,loc m z.2)
  dy i j z := m * u.dy (i*m+idx m z.1) (j*m+idx m z.2) (loc m z.1,loc m z.2)

variable {w h j : ℕ} {u : Potential} {x y : ℝ}

theorem cut_horizontal (hm : 0 < m) (hw : 0 < w)
    (hl : Horizontal w u (j/m) (zoom m (j%m) y)) : Horizontal (w*m) (cut m u) j y := by
  let F := fun i t => u.value i (j/m) (t,zoom m (j%m) y)
  exact ⟨fun _ hk => cut_along (hl.along _ ((Nat.div_lt_iff_lt_mul hm).mpr hk))
      (Nat.mod_lt _ hm),
    cut_match hm (F := F) hl.matchEdge, (cut_left m F).trans hl.left,
    (cut_right hm hw F).trans hl.right⟩

theorem cut_vertical (hm : 0 < m) (hl : Vertical h u (i/m) (zoom m (i%m) x)) :
    Vertical (h*m) (cut m u) i x := by
  let F := fun j t => u.value (i/m) j (zoom m (i%m) x,t)
  exact ⟨fun _ hk => cut_along (hl.along _ ((Nat.div_lt_iff_lt_mul hm).mpr hk))
      (Nat.mod_lt _ hm),
    cut_match hm (F := F) hl.matchEdge⟩

theorem join_horizontal (hm : 0 < m) (hw : 0 < w)
    (hl : Horizontal (w*m) u (j*m+idx m y) (loc m y)) : Horizontal w (join m u) j y := by
  let F := fun i t => u.value i (j*m+idx m y) (t,loc m y)
  let D := fun i t => u.dx i (j*m+idx m y) (t,loc m y)
  exact ⟨join_along hm (F := F) (D := D) hl.along hl.matchEdge,
    join_match hm (F := F) hl.matchEdge, (join_left m F).trans hl.left,
    (join_right hm hw F).trans hl.right⟩

theorem join_vertical (hm : 0 < m) (hl : Vertical (h*m) u (i*m+idx m x) (loc m x)) :
    Vertical h (join m u) i x := by
  let F := fun j t => u.value (i*m+idx m x) j (loc m x,t)
  let D := fun j t => u.dy (i*m+idx m x) j (loc m x,t)
  exact ⟨join_along hm (F := F) (D := D) hl.along hl.matchEdge,
    join_match hm (F := F) hl.matchEdge⟩

end Diffraction.Continuum.Mesh
