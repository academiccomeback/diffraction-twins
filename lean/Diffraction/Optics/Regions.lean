import Diffraction.Optics.Quotient
import Diffraction.Atlas.Book

set_option autoImplicit false
namespace Diffraction.Optics
open Atlas
open Enumeration.Manifest


/-! Split into orientations and exact costs of the least changed of
the four layers. A job can itself be subdivided by any subset of
choices of the top toggle. -/

abbrev Four := ℕ → ℕ → ℕ → ℕ → Bool

structure Task where
  n : ℕ
  k : ℕ
  u : ℕ
  w : ℕ
  v : ℕ
  z : ℕ
  finish : Four

def Task.turn (x : Task) : Task :=
  ⟨x.n,x.k,x.w,x.u,x.z,x.v,fun a c b d => x.finish c a d b⟩

def Task.swap (x : Task) : Task :=
  ⟨x.n,x.k,x.v,x.z,x.u,x.w,fun a c b d => x.finish b d a c⟩

def Task.reflect (x : Task) : Task :=
  ⟨x.n,x.k,x.u,x.w,rev x.n x.z,rev x.n x.v,
    fun a c b d => x.finish a c (rev x.n d) (rev x.n b)⟩

def Task.run (x : Task) (tie e width first a m r : ℕ) : Bool :=
  let f := fun b remain =>
    let fee := x.k-e-remain
    fee < e+tie || solve (fun c d => x.finish a c b d) x.n a b x.w x.z
      (x.k-e) (x.k-fee) width first
  trim f x.n (m*r) x.v (x.k-e) 0 true

abbrev Check := ℕ → ℕ → ℕ → Bool

def flip (n i : ℕ) (f : Check) : Check := fun a m r =>
  f (a ^^^ bit i) (m ^^^ bit (2*i)) (r ^^^ bit (2*(n-1-i)))

def choose (n : ℕ) (f : Check) : ℕ → ℕ → Check
  | 0, _ => f
  | j+1, w => fun a m r =>
    every (fun i => flip n i (choose n f j i) a m r) w

/-- For two or more edits in the least changed layer the key packs
its two highest changed positions. -/
def keys (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => n
  | _+2 => n*n

def block (n : ℕ) (f : Check) : ℕ → ℕ → Check
  | 0, _ => f
  | 1, i => flip n i f
  | e+2, u =>
    let i := u / n
    let j := u % n
    if j < i then flip n i (flip n j (choose n f e j)) else fun _ _ _ => true

def Task.window (x : Task) (tie e lo hi width first : ℕ) :=
  let n := x.n
  let a := x.u
  let m := spread n a
  let r := spread n (rev n a)
  let f := x.run tie e width first
  every (fun j => block n f e (lo+j) a m r) (hi-lo)

def Task.slice (x : Task) (tie e lo hi : ℕ) := x.window tie e lo hi 0 0

def Task.all (x : Task) (tie : ℕ) :=
  every (fun e => x.slice tie e 0 (keys x.n e)) ((x.k-tie)/2+1)

def Task.pair (x : Task) := x.all 0 && x.swap.all 1

def Task.region (x : Task) := x.pair && x.turn.pair

def Task.done (x : Task) := x.region && x.reflect.region

def confirmed (x : Entry) (u v : ℕ) :=
  (u == x.a && v == x.b) || (hits x.id).contains (u,v) || !(samePower x.s u v)

def problem (x : Entry) : Task :=
  let n := area x.s
  ⟨n,radius x.id,low n x.a,high n x.a,low n x.b,high n x.b,
    fun a c b d => confirmed x (join n a c) (join n b d)⟩

end Diffraction.Optics
