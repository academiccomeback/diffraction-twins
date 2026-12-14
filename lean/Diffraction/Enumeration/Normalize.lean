import Diffraction.Enumeration.Geometry
import Diffraction.Enumeration.Parity

/-! Normalization of the joint box. Translation and transverse axis
permutation preserve the two failure margins. Cropping empty layers can
only reduce the available positions for additions. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Finset Routing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι}
  {w w' a : Point ι} {A B : Routing.Mask ι}

theorem Robust.problem (h : Robust x w A B) (tight : Joint w A B) : Problem x w A B :=
  ⟨h.insideA,h.insideB,tight,h.same,h.contacts,h.live,h.dead⟩

def reframe (σ : Equiv.Perm ι) (a : Point ι) : Point ι ≃ Point ι where
  toFun p := fun i => p (σ i) - a (σ i)
  invFun p := fun i => p (σ.symm i) + a i
  left_inv := by intro p; funext i; simp
  right_inv := by intro p; funext i; simp

variable {σ : Equiv.Perm ι}

omit [Fintype ι] [DecidableEq ι] in
theorem reframe_apply (σ : Equiv.Perm ι) (a p : Point ι) (i : ι) :
    reframe σ a p i = p (σ i)-a (σ i) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem reframe_inv (σ : Equiv.Perm ι) (a p : Point ι) (i : ι) :
    (reframe σ a).symm p i = p (σ.symm i)+a i := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem reframe_face (σ : Equiv.Perm ι) (a : Point ι) {p q : Point ι} :
    Face (reframe σ a p) (reframe σ a q) ↔ Face p q := by
  constructor
  · rintro ⟨i,adj,rest⟩
    rw [reframe_apply,reframe_apply] at adj
    refine ⟨σ i,by omega,?_⟩
    intro j ne
    have h := rest (σ.symm j) (fun he => ne (σ.symm_apply_eq.mp he))
    simpa only [reframe_apply,Equiv.apply_symm_apply,sub_left_inj] using h
  · rintro ⟨i,adj,rest⟩
    refine ⟨σ.symm i,?_,?_⟩
    · simp only [reframe_apply,Equiv.apply_symm_apply]
      omega
    · intro j ne
      have := rest (σ j) (fun he => ne (σ.eq_symm_apply.mpr he))
      rw [reframe_apply,reframe_apply,this]

omit [DecidableEq ι] in
private theorem image_iff (f : Point ι ≃ Point ι) (p : Point ι) :
    p ∈ A.image f ↔ f.symm p ∈ A := by
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    simpa using hq
  · exact fun h => mem_image.mpr ⟨_,h,f.apply_symm_apply _⟩

omit [DecidableEq ι] in
private theorem image_inverse (f : Point ι ≃ Point ι) (A : Routing.Mask ι) :
    (A.image f.symm).image f = A := by
  ext p
  rw [image_iff,image_iff]
  simp

omit [DecidableEq ι] in
private theorem cross_map {f : Point ι → Point ι}
    (cross : Cross x Face w A) (same : w' x = w x) (axis : ∀ p, f p x = p x)
    (edge : ∀ {p q}, Face p q → Face (f p) (f q)) : Cross x Face w' (A.image f) := by
  obtain ⟨p,path,exit⟩ := cross
  refine ⟨f p,?_,by rw [axis,exit,same]⟩
  clear exit
  induction path with
  | start hp left => exact .start (mem_image_of_mem _ hp) (by rw [axis,left])
  | next _ hq adj ih => exact .next ih (mem_image_of_mem _ hq) (edge adj)

omit [DecidableEq ι] in
private theorem reframe_corr (σ : Equiv.Perm ι) (a : Point ι)
    (A : Routing.Mask ι) (t : Point ι) :
    correlation (A.image (reframe σ a)) t = correlation A (fun i => t (σ.symm i)) := by
  let f := reframe σ a
  refine card_bij' (fun z _ => (f.symm z.1,f.symm z.2)) (fun z _ => (f z.1,f z.2))
    ?_ ?_ (fun z _ => by simp) (fun z _ => by simp)
  · intro z hz
    obtain ⟨both,rfl⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp both
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(image_iff _ _).mp h₁,(image_iff _ _).mp h₂⟩,?_⟩
    funext i
    simp [f,reframe_inv]
  · intro z hz
    obtain ⟨both,e⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp both
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ h₁,mem_image_of_mem _ h₂⟩,?_⟩
    funext i
    have h := congrFun e (σ i)
    simpa [f,reframe_apply] using h

/-- Move the occupied sites by an affine coordinate change. The target box
need only pull back inside the original one, so an empty exterior layer
may be discarded. -/
theorem Robust.reframe (h : Robust x w A B) (fixed : σ x = x) (left : a x = 0)
    (same : w' x = w x) (pos : ∀ i, 0 < w' i)
    (keep : (A ∪ B).image (Enumeration.reframe σ a) ⊆ box w')
    (inside : ∀ p ∈ box w', (Enumeration.reframe σ a).symm p ∈ box w) :
    Robust x w' (A.image (Enumeration.reframe σ a)) (B.image (Enumeration.reframe σ a)) := by
  let f := Enumeration.reframe σ a
  rw [image_union,union_subset_iff] at keep
  have ax (p : Point ι) : f p x = p x := by simp [f,reframe_apply,fixed,left]
  have inv (p : Point ι) : f.symm p x = p x := by
    simpa using (ax (f.symm p)).symm
  have edge {p q : Point ι} (e : Face p q) : Face (f.symm p) (f.symm q) := by
    apply (reframe_face σ a).mp
    simp [← show f = Enumeration.reframe σ a from rfl,e]
  have undo (A : Routing.Mask ι) : (A.image f).image f.symm = A := image_inverse f.symm A
  refine ⟨pos,keep.1,keep.2,?_,?_,?_,?_⟩
  · intro t
    rw [reframe_corr,reframe_corr,h.same]
  · intro p contact
    rw [image_iff,image_iff]
    apply h.contacts
    change f.symm p x = 0 ∨ f.symm p x + 1 = w x
    rw [inv,← same]
    exact contact
  · obtain ⟨E,sub,cost,cut⟩ := wire_spec x w' (A.image f)
    have sub' : E.image f.symm ⊆ A := (image_subset_image sub).trans (undo A).le
    have blocked : ¬ Cross x Face w (A \ E.image f.symm) := by
      intro path
      have path' := cross_map path same ax (fun e => (reframe_face σ a).mpr e)
      rw [image_sdiff _ _ f.injective,image_inverse] at path'
      exact cut path'
    have price := h.wireBound.trans (wire_le sub' blocked)
    rw [card_image_of_injective _ f.symm.injective,cost] at price
    exact price
  · have valid : Valid x w' (free ι) := ⟨pos,rfl,fun _ _ e => by cases e⟩
    have sol := gapIn_spec (step:=Face) valid (B.image f) (fun h => h)
    rw [ConnectedWith,scope_free,inter_eq_left.mpr keep.2] at sol
    obtain ⟨E,sub,cost,path⟩ := sol
    have use : ConnectedWith x Face w (free ι) B (E.image f.symm).card := by
      rw [ConnectedWith,scope_free,inter_eq_left.mpr h.insideB]
      refine ⟨E.image f.symm,image_subset_iff.mpr ?_,rfl,?_⟩
      · intro p hp
        obtain ⟨box',no⟩ := mem_sdiff.mp (sub hp)
        exact mem_sdiff.mpr ⟨inside p box',fun h => no ((image_iff f _).mpr h)⟩
      · have path' := cross_map path same.symm inv edge
        rw [image_union,undo] at path'
        exact path'
    have price := h.gapBound.trans use.lower
    rw [card_image_of_injective _ f.symm.injective,cost] at price
    exact price

/-- The two transverse dimensions may be sorted by a permutation fixing
the electrode axis. -/
theorem Robust.permute (h : Robust x w A B) (tight : Joint w A B) (fixed : σ x = x) :
    Robust x (w ∘ σ) (A.image (Enumeration.reframe σ 0)) (B.image (Enumeration.reframe σ 0)) ∧
      Joint (w ∘ σ) (A.image (Enumeration.reframe σ 0)) (B.image (Enumeration.reframe σ 0)) := by
  constructor
  · apply h.reframe fixed rfl (by simp [fixed]) (fun i => h.positive (σ i))
    · apply image_subset_iff.mpr
      intro p hp
      have old := union_subset h.insideA h.insideB hp
      apply mem_box.mpr
      intro i
      simpa [reframe_apply] using mem_box.mp old (σ i)
    · intro p hp
      apply mem_box.mpr
      intro i
      simpa [reframe_inv] using mem_box.mp hp (σ.symm i)
  · intro i
    obtain ⟨⟨p,hp,left⟩,⟨q,hq,right⟩⟩ := tight (σ i)
    rw [← image_union]
    exact ⟨⟨_,mem_image_of_mem _ hp,by simp [reframe_apply,left]⟩,
      ⟨_,mem_image_of_mem _ hq,by simpa [reframe_apply] using right⟩⟩

/-- The common bounding box has the original width and no larger
transverse sides. Its translated pair satisfies the search hypotheses. -/
theorem Robust.trim (h : Robust x w A B) :
    ∃ a v : Point ι, a x = 0 ∧ v x = w x ∧ (∀ i, 0 ≤ a i ∧ a i + v i ≤ w i) ∧
      Robust x v (A.image (· - a)) (B.image (· - a)) ∧
      Joint v (A.image (· - a)) (B.image (· - a)) := by
  let S := A ∪ B
  have sub : S ⊆ box w := union_subset h.insideA h.insideB
  have pr := h.live
  obtain ⟨r,path,right⟩ := pr
  have hr : r ∈ S := mem_union_left _ path.mem
  have ne : S.Nonempty := ⟨r,hr⟩
  have start : ∃ p ∈ A, p x = 0 := by
    clear hr right
    induction path with
    | start mem left => exact ⟨_,mem,left⟩
    | next _ _ _ ih => exact ih
  obtain ⟨l,hl,left⟩ := start
  let f := fun (i : ι) (p : Point ι) => p i
  let a := fun i => (S.image (f i)).min' (ne.image _)
  let b := fun i => (S.image (f i)).max' (ne.image _)
  let v := fun i => b i-a i+1
  have low (i) : ∃ p ∈ S, p i = a i := mem_image.mp (min'_mem (S.image (f i)) (ne.image _))
  have high (i) : ∃ p ∈ S, p i = b i := mem_image.mp (max'_mem (S.image (f i)) (ne.image _))
  have bounds (p) (hp : p ∈ S) (i) : a i ≤ p i ∧ p i ≤ b i :=
    ⟨min'_le _ _ (mem_image_of_mem (f i) hp),le_max' _ _ (mem_image_of_mem (f i) hp)⟩
  have margins (i) : 0 ≤ a i ∧ a i + v i ≤ w i := by
    obtain ⟨p,hp,ep⟩ := low i
    obtain ⟨q,hq,eq⟩ := high i
    have := mem_box.mp (sub hp) i
    have := mem_box.mp (sub hq) i
    unfold v
    omega
  have ax : a x = 0 := by
    have := bounds l (mem_union_left _ hl) x
    have := margins x
    omega
  have vx : v x = w x := by
    have := bounds r hr x
    have := margins x
    unfold v at *
    omega
  have pos (i) : 0 < v i := by
    have := bounds r hr i
    unfold v
    omega
  refine ⟨a,v,ax,vx,margins,?_,?_⟩
  · apply h.reframe (σ:=Equiv.refl ι) rfl ax vx pos
    · apply image_subset_iff.mpr
      intro p hp
      apply mem_box.mpr
      intro i
      have := bounds p hp i
      change 0 ≤ p i-a i ∧ p i-a i < b i-a i+1
      omega
    · intro p hp
      apply mem_box.mpr
      intro i
      have := margins i
      have := mem_box.mp hp i
      change 0 ≤ p i+a i ∧ p i+a i < w i
      omega
  · intro i
    obtain ⟨p,hp,ep⟩ := low i
    obtain ⟨q,hq,eq⟩ := high i
    rw [← image_union]
    exact ⟨⟨_,mem_image_of_mem _ hp,by simp [ep]⟩,
      ⟨_,mem_image_of_mem _ hq,by simp [v,eq]⟩⟩

end Diffraction.Enumeration
