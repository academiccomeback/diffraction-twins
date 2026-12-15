import Diffraction.Atlas.P25Check

/-! Proof that a true counterexample survives every partial test and
must be listed by the terminal test, regardless of the chosen schedule. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas.P25
open Routing Enumeration Enumeration.Manifest Enumeration.Grid Enumeration.Matrix
variable {x : Entry} {k n j r : ℕ} {A B : Routing.Mask Axis} {u v : Index Axis}
  {U V : Poly Axis ℤ} {f : Table} {a b : Image}

theorem Instance.ends_pass (h : Instance x k A B u v U V) (row : Row f (bits u v U V) r) :
    (P25.ends f (lengths u) (lengths v)).testBit r = true := by
  have l : Stores f r u (parity U) id := by
    intro i a hi e
    rw [byKey_eq,id] at e
    rw [row.read e,bits,witness_first hi]
  have m : Stores f r v (parity V) (second (lengths u) (lengths v)) := by
    intro i a hi e
    rw [byKey_eq] at e
    rw [row.read e,bits,h.inputs.witness_second hi]
  simp only [P25.ends,orientation,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨⟨h.edge.imp (l.edge row.live h.inputs.fitU) (l.edge row.live h.inputs.fitU),
    m.edge row.live h.inputs.fitV h.ends⟩,l.ne_rev row.live h.inputs.fitU h.neU,
    m.ne_rev row.live h.inputs.fitV h.neV⟩

theorem Instance.lags (h : Instance x k A B u v U V)
    (ha : Shows x.s r a A) (hb : Shows x.s r b B) (bits : ℕ) (checks : List ℕ) :
    (Matrix.lags x.s (lengths u) (lengths v) a b bits checks).testBit r = false := by
  have vol : 0 < x.s.volume := by
    have hx := h.positive 0
    have hy := h.positive 1
    have hz := h.positive 2
    simp only [dims,xyz_x,xyz_y,xyz_z] at hx hy hz
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,Matrix.lags,unionBits_bit]
  rintro ⟨y,hy,yes⟩
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
  have hi := Nat.mod_lt t vol
  have hj := Nat.mod_lt (t/x.s.volume) vol
  apply Bool.eq_false_iff.mp _ yes
  unfold Matrix.lag
  dsimp only
  have p := h.problem.optical
  split
  · exact window_pass ha hb.direct hi hj
      (fun w => w.equal p.insideP p.insideQ h.signed (no_clips _)) _
  split
  · exact window_pass ha hb.direct hi hj
      (fun w => w.equal p.insideP p.insideQ h.signed (clips_flat _)) _
  · exact window_pass ha hb.invert hi hj
      (fun w => w.rotated p.insideP p.insideQ h.signed (clips_flat _)) _

theorem Instance.sift (h : Instance x k A B u v U V) (repr : Represents f (bits u v U V))
    (st : Step) :
    Represents (P25.sift x k (lengths u) (lengths v)
      (polynomials x.s (lengths u) (lengths v)) st f) (bits u v U V) := by
  obtain ⟨i,row⟩ := repr
  have opt := h.problem.optical
  let t := polynomials x.s (lengths u) (lengths v)
  let a := draw f (lengths u) (lengths v) false t
  let b := draw f (lengths u) (lengths v) true t
  obtain ⟨ha,hb⟩ : Shows x.s i a A ∧ Shows x.s i b B :=
    h.inputs.draw_pair row opt.insideP opt.insideQ h.binary
  let d := if st.flags.testBit 0 then f.live &&& P25.ends f (lengths u) (lengths v) else f.live
  let e := if st.flags.testBit 1 then
      excess x.s.volume k a x.a d ||| excess x.s.volume k b x.b d
    else 0
  let g := drop {f with live := d}
    (e ||| Matrix.lags x.s (lengths u) (lengths v) a b st.bits st.checks)
  have hd : d.testBit i = true := by
    unfold d
    split
    · simp [row.live,h.ends_pass row]
    · exact row.live
  have he : e.testBit i = false := by
    unfold e
    split
    · simp [excess_pass opt.insideP ha hd opt.first,excess_pass opt.insideQ hb hd opt.second]
    · simp
  have rg : Row {f with live := d} (bits u v U V) i := ⟨row.lt,hd,row.data⟩
  have pg : Represents g (bits u v U V) :=
    ⟨i,rg.drop (by simp [he,h.lags ha hb])⟩
  change Represents (if st.flags.testBit 2 then compact g else g) _
  split
  · exact pg.compact
  · exact pg

theorem Instance.scan (h : Instance x k A B u v U V) (repr : Represents f (bits u v U V))
    (st : List Step) (n : ℕ) :
    Represents (P25.scan x k (lengths u) (lengths v)
      (polynomials x.s (lengths u) (lengths v)) st n f) (bits u v U V) := by
  induction st generalizing f n with
  | nil => exact repr
  | cons t ts ih =>
    rw [P25.scan]
    split
    · exact repr
    · exact ih (h.sift (repr.expand _) _) _

theorem Instance.resolve (h : Instance x k A B u v U V)
    (repr : Represents f (bits u v U V))
    (e : P25.resolve x (lengths u) (lengths v)
      (polynomials x.s (lengths u) (lengths v)) f = true) :
    (encode x.s A,encode x.s B) ∈ extra x := by
  obtain ⟨i,row⟩ := repr
  have opt := h.problem.optical
  have nz : f.live ≠ 0 := fun eq => by have := row.live; simp [eq] at this
  let t := polynomials x.s (lengths u) (lengths v)
  let a := draw f (lengths u) (lengths v) false t
  let b := draw f (lengths u) (lengths v) true t
  obtain ⟨ha,hb⟩ : Shows x.s i a A ∧ Shows x.s i b B :=
    h.inputs.draw_pair row opt.insideP opt.insideQ h.binary
  simp only [P25.resolve,beq_iff_eq,nz,↓reduceIte,Bool.and_eq_true] at e
  have pa := Packed.lane_pack row.lt ha opt.insideP (by simp [a,draw,t,polynomials]) e.1.1
  have pb := Packed.lane_pack row.lt hb opt.insideQ (by simp [b,draw,t,polynomials]) e.1.2
  have eq := every_pass (row.lt.trans Nat.lt_log2_self) row.live e.2
  change recognized x f.width (Packed.pack f.width a) (Packed.pack f.width b) (0+i) = true at eq
  rw [recognized,zero_add,fetch_lane pa (encode_lt opt.insideP),
    fetch_lane pb (encode_lt opt.insideQ),Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,beq_iff_eq,List.contains_iff_mem] at eq
  rcases eq with eq | m
  · exfalso
    rcases opt.changed with n | n
    · exact n (by rw [Entry.A,← eq.1,pixels_encode opt.insideP])
    · exact n (by rw [Entry.B,← eq.2,pixels_encode opt.insideQ])
  · exact m

end Diffraction.Atlas.P25
