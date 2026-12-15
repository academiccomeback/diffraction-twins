import Diffraction.Atlas.Orient
import Diffraction.Atlas.Bits

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! The order of the generator's data is immaterial. The independent
enumeration of simultaneous symmetries is a permutation of each sorted
table. The strict order prevents multiplicities or overlapping orbits. -/

theorem mix_perm (k : ℕ) (a b : List Pair) : (mix k a b).Perm (a ++ b) := by
  induction k generalizing a b with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    cases a with
    | nil => simp [mix]
    | cons x xs =>
      cases b with
      | nil => simp [mix]
      | cons y ys =>
        rw [mix]
        split
        · exact (ih xs (y::ys)).cons _
        exact ((ih (x::xs) ys).cons y).trans (List.perm_middle.symm)

theorem arrange_perm (k : ℕ) (a : List Pair) : (arrange k a).Perm a := by
  induction k generalizing a with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rcases a with _|⟨a,_|⟨b,c⟩⟩
    · exact List.Perm.refl _
    · exact List.Perm.refl _
    rw [arrange]
    let l := a::b::c
    let n := l.length/2
    exact (mix_perm _ _ _).trans (((ih (l.take n)).append (ih (l.drop n))).trans
      (List.Perm.of_eq (List.take_append_drop n l)))

theorem lex_trans {a b c : Pair} (h : lex a b = true) (e : lex b c = true) :
    lex a c = true := by
  simp only [lex,decide_eq_true_eq] at *
  omega

theorem inOrder_sorted {l : List Pair} (h : inOrder l = true) :
    l.Pairwise (fun a b => lex a b = true) := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    rcases t with _|⟨b,t⟩
    · simp
    rw [inOrder,Bool.and_eq_true] at h
    have e := ih h.2
    refine .cons ?_ e
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact h.1
    exact lex_trans h.1 ((List.pairwise_cons.mp e).1 _ hc)

theorem inOrder_nodup {l : List Pair} (h : inOrder l = true) : l.Nodup := by
  apply (inOrder_sorted h).imp
  intro p q e a
  subst q
  simp [lex] at e

variable {s : Shape} {x y : Entry} {p : Pair}

theorem cert_perm (h : check s = true) : (atlas s).Perm (variants s) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  rw [← h.1.2]
  exact arrange_perm _ _

theorem cert_nodup (h : check s = true) : (atlas s).Nodup := by
  simp only [check,Bool.and_eq_true] at h
  exact inOrder_nodup h.1.1

theorem equivalent (h : check s = true) :
    p ∈ atlas s ↔ ∃ x ∈ entries, x.s = s ∧ ∃ g < sym s, oriented x g = p := by
  rw [(cert_perm h).mem_iff,variants,List.mem_flatMap]
  simp only [forShape,List.mem_filter,beq_iff_eq,forms,List.mem_dedup,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨x,⟨hx,rfl⟩,m⟩
    exact ⟨x,hx,rfl,m⟩
  rintro ⟨x,hx,rfl,m⟩
  exact ⟨x,⟨hx,rfl⟩,m⟩

theorem no_overlap (h : check s = true) (hx : x ∈ forShape s) (hy : y ∈ forShape s)
    (a : p ∈ forms x) (b : p ∈ forms y) : x = y := by
  have nodup := (cert_perm h).nodup_iff.mp (cert_nodup h)
  have pw := (List.nodup_flatMap.mp nodup).2
  have : Std.Symm (Function.onFun List.Disjoint forms) :=
    ⟨fun _ _ d => List.Disjoint.symm d⟩
  by_contra n
  exact List.disjoint_left.mp (pw.forall hx hy n) a b

theorem correct_size (h : check s = true) (hx : x ∈ forShape s) :
    (forms x).length = x.orbit := by
  simp only [check,Bool.and_eq_true] at h
  exact eq_of_beq (List.all_eq_true.mp h.2 x hx)

end Diffraction.Atlas
