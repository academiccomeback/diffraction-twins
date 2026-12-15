import Diffraction.Optics.Multipliers
import Diffraction.Optics.Windows

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! There is always a paired layer costing at most k in total, as
the two originals can change by at most k each. Order its two words
by cost, breaking ties toward the original order. -/

structure Feasible (x : Task) (a c b d : ℕ) : Prop where
  u : x.u < 2^x.n
  w : x.w < 2^x.n
  v : x.v < 2^x.n
  z : x.z < 2^x.n
  sa : a < 2^x.n
  sc : c < 2^x.n
  sb : b < 2^x.n
  sd : d < 2^x.n
  first : wt x.n x.u a + wt x.n x.w c ≤ x.k
  second : wt x.n x.v b + wt x.n x.z d ≤ x.k

variable {x : Task} {a c b d tie n : ℕ}

theorem Feasible.swap (h : Feasible x a c b d) : Feasible x.swap b d a c :=
  ⟨h.v,h.z,h.u,h.w,h.sb,h.sd,h.sa,h.sc,h.second,h.first⟩

theorem Feasible.turn (h : Feasible x a c b d) : Feasible x.turn c a d b :=
  ⟨h.w,h.u,h.z,h.v,h.sc,h.sa,h.sd,h.sb,(add_comm _ _).trans_le h.first,
    (add_comm _ _).trans_le h.second⟩

theorem Feasible.reflect (h : Feasible x a c b d) :
    Feasible x.reflect a c (rev x.n d) (rev x.n b) := by
  refine ⟨h.u,h.w,rev_small _ _,rev_small _ _,h.sa,h.sc,
    rev_small _ _,rev_small _ _,h.first,?_⟩
  simp only [Task.reflect,wt_rev]
  exact (add_comm _ _).trans_le h.second

theorem wt_symm (n a b : ℕ) : wt n a b = wt n b a := by
  rw [wt,wt,Nat.xor_comm]

theorem play (h : Feasible x a c b d) (alg : Aligned x.n a c b d)
    (paid : wt x.n x.u a + wt x.n x.v b ≤ x.k)
    (cheaper : wt x.n x.u a + tie ≤ wt x.n x.v b) (ok : Works x tie) :
    x.finish a c b d = true := by
  let e := wt x.n x.u a
  let t := wt x.n x.v b
  have lim : e ≤ (x.k-tie)/2 := by unfold e;omega
  obtain ⟨w,hw,test⟩ := run_selected h.u h.sa (show wt x.n x.u a = e by rfl) (ok _ lim)
  refine solve_ok (f:=fun u v => x.finish a u b v) (k:=x.k-e) (l:=x.k-t)
    hw h.sc h.sd h.w h.z ?_ ?_ alg ?_
  · rw [wt_symm];have := h.first;unfold e;omega
  · rw [wt_symm];have := h.second;unfold t;omega
  intro p hp
  have z := test p hp
  let tail := fun b remain =>
    let fee := x.k-e-remain
    fee < e+tie || solve (fun c d => x.finish a c b d) x.n a b x.w x.z
      (x.k-e) (x.k-fee) w p
  have cost : t ≤ x.k-e := by unfold t e;omega
  have check := trim_ok (f:=tail) (off:=0) (allow:=true) h.sb h.v (.inl rfl) alg.first cost z
  have eq : x.k-e-(x.k-e-wt x.n x.v b) = t := Nat.sub_sub_self cost
  have cheap : e+tie ≤ t := cheaper
  simp only [tail,Nat.shiftLeft_zero,eq,not_lt.mpr cheap,decide_false,Bool.false_or] at check
  exact check

theorem pair_ok (h : Feasible x a c b d) (alg : Aligned x.n a c b d)
    (paid : wt x.n x.u a + wt x.n x.v b ≤ x.k)
    (p : Works x 0) (q : Works x.swap 1) : x.finish a c b d = true := by
  rcases le_or_gt (wt x.n x.u a) (wt x.n x.v b) with small | big
  · exact play h alg paid small p
  have u := play h.swap alg.swap ((add_comm _ _).trans_le paid) big q
  exact u

theorem layer_ok (h : Feasible x a c b d) (alg : Aligned x.n a c b d)
    (p : Works x 0) (q : Works x.swap 1) (r : Works x.turn 0) (s : Works x.turn.swap 1) :
    x.finish a c b d = true := by
  by_cases cheap : wt x.n x.u a + wt x.n x.v b ≤ x.k
  · exact pair_ok h alg cheap p q
  have second : wt x.n x.w c + wt x.n x.z d ≤ x.k := by
    have := h.first
    have := h.second
    omega
  have u := pair_ok h.turn alg.turn second r s
  exact u

theorem finish_ok (h : Feasible x a c b d)
    (alg : Aligned x.n a c b d ∨ Aligned x.n a c (rev x.n d) (rev x.n b))
    (ok : Complete x) : x.finish a c b d = true := by
  obtain ⟨p,q,r,s,t,u,v,w⟩ := ok
  rcases alg with first|second
  · exact layer_ok h first p q r s
  have test := layer_ok h.reflect second t u v w
  simpa only [Task.reflect,rev_rev h.sb,rev_rev h.sd] using test

end Diffraction.Optics
