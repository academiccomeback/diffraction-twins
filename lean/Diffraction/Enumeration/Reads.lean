import Diffraction.Enumeration.CrossLag

/-! Positional correspondence for lag windows, including the complete
inversion used when the first factor is flat. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Matrix
open Manifest Routing Grid Finset

variable {s c p q : Shape} {A B : Routing.Mask Axis} {x y : Point Axis}
  {a b : Image} {i j k r : ℕ} {back : Bool} {ts xs : List ℕ}

theorem pos_add (s : Shape) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    pos s (x+y) = pos s x + pos s y := by
  simp only [pos,Pi.add_apply,Int.toNat_add (hx _) (hy _)]
  ring

theorem flip_voxel (hi : i < s.volume) :
    voxel s (flip s i) = mirror (dims s) (voxel s i) := by
  let a := voxel s i
  let b := mirror (dims s) a
  have ha : a ∈ box (dims s) := voxel_mem hi
  have hb : b ∈ box (dims s) := by
    apply mem_box.mpr
    intro k
    have := mem_box.mp ha k
    unfold b mirror
    omega
  have eq (k : Axis) : (a k).toNat + (b k).toNat + 1 = (dims s k).toNat := by
    have := mem_box.mp ha k
    unfold b mirror
    omega
  have x := eq 0
  have y := eq 1
  have z := eq 2
  simp only [dims,xyz_x,xyz_y,xyz_z,Int.toNat_natCast] at x y z
  have rel : pos s a + pos s b + 1 = s.volume := by
    rw [pos,pos,add_add_add_comm,← left_distrib,add_add_add_comm,← left_distrib]
    rw [Shape.volume,← z,← y,← x]
    ring
  have : pos s a = i := pos_voxel s i
  have t : flip s i = pos s b := by unfold flip; omega
  rw [t,voxel_pos hb]

def Views (s : Shape) (r : ℕ) (a : Image) (back : Bool) (A : Routing.Mask Axis) : Prop :=
  ∀ ⦃j z : ℕ⦄, j < s.volume → peek a (mirrorId s back j) = some z →
    (z.testBit r = true ↔ voxel s j ∈ A)

theorem Shows.direct (h : Shows s r a A) : Views s r a false A := by
  intro i c hi known
  exact h hi known

theorem Shows.invert (h : Shows s r b B) : Views s r b true (inverted (dims s) B) := by
  intro i c hi known
  rw [h (flip_lt hi) known,flip_voxel hi,inverted,mem_image]
  constructor
  · exact fun mem => ⟨_,mem,mirror_twice _ _⟩
  · rintro ⟨q,hq,e⟩
    rwa [← e,mirror_twice]

def both (s : Shape) (i j : ℕ) (A : Routing.Mask Axis) (t : ℕ) : ℕ :=
  if voxel s (i+t) ∈ A ∧ voxel s (j+t) ∈ A then 1 else 0

theorem gather_count (h : Views s r a back A)
    (valid : ∀ t ∈ ts, i+t < s.volume ∧ j+t < s.volume)
    (e : gather s a back i j ts = some xs) :
    countAt r xs = (ts.map (both s i j A)).sum := by
  induction ts generalizing xs with
  | nil =>
    rw [gather] at e
    rw [← Option.some.inj e]
    rfl
  | cons t l ih =>
    obtain ⟨hl,hr⟩ := valid t List.mem_cons_self
    rw [gather] at e
    split at e
    · contradiction
    · next x ex =>
      split at e
      · contradiction
      · next y ey =>
        split at e
        · contradiction
        · next z ez =>
          rw [← Option.some.inj e,countAt_cons,ih (fun m hm => valid _ (List.mem_cons_of_mem _ hm)) ez,
            List.map_cons,List.sum_cons]
          have u := h hl ex
          have v := h hr ey
          simp only [Nat.testBit_and,both,← u,← v]
          cases x.testBit r <;> cases y.testBit r <;> simp

theorem WindowOK.indexed (w : WindowOK s c (locate s i) (locate s j))
    (hk : k < (spanBox s c (locate s i) (locate s j)).volume) :
    let l := spanBox s c (locate s i) (locate s j)
    let t := place s (locate l k)
    (i+t < s.volume ∧ voxel s (i+t) = dims (locate s i) + voxel l k) ∧
    (j+t < s.volume ∧ voxel s (j+t) = dims (locate s j) + voxel l k) := by
  let l := spanBox s c (locate s i) (locate s j)
  have hk' : voxel l k ∈ box (dims l) := voxel_mem hk
  have mem := w.shift hk'
  have step (d : ℕ) (h : dims (locate s d) ∈ box (dims s))
      (g : dims (locate s d) + voxel l k ∈ box (dims s)) :
      d + place s (locate l k) < s.volume ∧
      voxel s (d + place s (locate l k)) = dims (locate s d) + voxel l k := by
    have eq := pos_add s (fun t => (mem_box.mp h t).1) (fun t => (mem_box.mp hk' t).1)
    rw [dims_locate,pos_voxel] at eq
    rw [place_eq,dims_locate,← eq]
    exact ⟨pos_lt g,voxel_pos g⟩
  exact ⟨step i w.first mem.1.1,step j w.last mem.2.1⟩

theorem WindowOK.read (w : WindowOK s c (locate s i) (locate s j))
    (h : Views s r a back A)
    (e : gather s a back i j (offsets s (spanBox s c (locate s i) (locate s j))) = some xs) :
    countAt r xs = hits s c (locate s i) (locate s j) A := by
  let l := spanBox s c (locate s i) (locate s j)
  have valid : ∀ t ∈ offsets s l, i+t < s.volume ∧ j+t < s.volume := by
    intro t ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    have ix := w.indexed (List.mem_range.mp hk)
    exact ⟨ix.1.1,ix.2.1⟩
  rw [gather_count h valid e,offsets,List.map_map,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range,hits,card_filter]
  apply sum_bij (fun t _ => voxel l t)
  · exact fun _ h => voxel_mem (mem_range.mp h)
  · intro k _ m _ e
    simpa using congrArg (pos l) e
  · exact fun x hx => ⟨_,mem_range.mpr (pos_lt hx),voxel_pos hx⟩
  · intro k hk
    have ix := w.indexed (mem_range.mp hk)
    simp only [Function.comp_apply,both,l,ix.1.2,ix.2.2]

end Diffraction.Enumeration.Matrix
