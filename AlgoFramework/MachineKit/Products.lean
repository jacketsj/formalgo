import MachineKit.Codec

/-! Product codecs compose at the type boundary. Neither component gets
access to the other's scratch variables or mutable arrays. -/
namespace MachineKit.Control
open Formalgo.Lib.IR Layout
variable {A B : Type} [Layout A] [Layout B] [Formalgo.Code A Nat] [Formalgo.Code B Nat]

namespace Reader

instance (priority := low) ofFlat [Flat A] : Reader A where
  read b := readSpan b (width (A := A))
  formed _ := readSpan_wf ..
  factor := 1
  sound := by
    intro W b x st rest _ _ hin hv
    have eq : words x = fields x := (Flat.encode x).symm
    rw [eq] at hin hv ⊢
    obtain ⟨out, run, span, hi, hh, ho, frame⟩ := readSpan_run (base := b) (st := st) hin hv
    rw [length] at run ⊢
    rw [Flat.empty x, List.append_nil, Nat.one_mul]
    exact ⟨out, _, run, le_rfl, hi, ho, hh, fun i h => frame i (.inl h),
      span, hv, by simp [Bounded]⟩

/-- The postcondition common to the two decoder interfaces. -/
abbrev Result (W pos : Nat) (x : A) (st : State) (rest : List Nat)
    (stmt : Stmt) (factor : Nat) : Prop :=
  ∃ out k, Exec [] W stmt st out k ∧ k ≤ factor * ((words x).length + 1) ∧
    out.inStream = rest ∧ out.outStream = st.outStream ∧
    out.heap = st.heap ++ arrays x ∧ (∀ i < pos, out.env i = st.env i) ∧
    Span pos (fields x) out.env ∧ (∀ n ∈ fields x, n < W) ∧ Bounded W (arrays x)

/-- Compose the two execution contracts for a product decoder. Additional
decoder-specific hypotheses may be supplied by the caller. -/
theorem pairSound {W pos : Nat} {x : A × B} {st : State} {rest : List Nat}
    {a b : Stmt} {fa fb : Nat}
    (room : st.heap.length + count (A := A × B) < W)
    (hin : st.inStream = words x ++ rest) (cap : ∀ n ∈ words x, n < W)
    (left : st.heap.length + count (A := A) < W →
      st.inStream = words x.1 ++ (words x.2 ++ rest) → (∀ n ∈ words x.1, n < W) →
      Result W pos x.1 st (words x.2 ++ rest) a fa)
    (right : ∀ {mid : State}, mid.heap.length + count (A := B) < W →
      mid.inStream = words x.2 ++ rest → (∀ n ∈ words x.2, n < W) →
      Result W (pos + width (A := A)) x.2 mid rest b fb) :
    Result W pos x st rest (.seq a b) (fa + fb) := by
  change st.heap.length + (count (A := A) + count (A := B)) < W at room
  change st.inStream = (words x.1 ++ words x.2) ++ rest at hin
  rw [List.append_assoc] at hin
  change ∀ n ∈ words x.1 ++ words x.2, n < W at cap
  obtain ⟨mid, i, hr, hc, hi, ho, hh, hf, hs, hv, hb⟩ :=
    left (by omega) hin
      (fun _ h => cap _ (List.mem_append_left _ h))
  obtain ⟨out, j, er, ec, ei, eo, eh, ef, es, ev, eb⟩ :=
    right (mid := mid)
      (by rw [hh, List.length_append, blocks]; omega) hi
      (fun _ h => cap _ (List.mem_append_right _ h))
  refine ⟨out, i + j, .seq hr er, ?_, ei, eo.trans ho, ?_, ?_, ?_, ?_, ?_⟩
  · change _ ≤ _ * ((words x.1 ++ words x.2).length + 1)
    rw [Nat.add_mul, List.length_append]
    exact Nat.add_le_add (hc.trans (Nat.mul_le_mul_left _ (by omega)))
      (ec.trans (Nat.mul_le_mul_left _ (by omega)))
  · change _ = st.heap ++ (arrays x.1 ++ arrays x.2)
    rw [eh, hh, List.append_assoc]
  · exact fun i lt => (ef i (by omega)).trans (hf i lt)
  · apply Span.append.mpr
    refine ⟨fun i lt => (ef _ ?_).trans (hs i lt), ?_⟩
    · rw [length] at lt
      omega
    · rwa [length]
  · intro v h
    exact (List.mem_append.mp h).elim (hv v) (ev v)
  · intro ar h
    exact (List.mem_append.mp h).elim (hb ar) (eb ar)

instance pair [a : Reader A] [b : Reader B] : Reader (A × B) where
  read pos := .seq (a.read pos) (b.read (pos + width (A := A)))
  formed _ := ⟨a.formed _, b.formed _⟩
  factor := a.factor + b.factor
  sound := by
    intro W pos x st rest hw room hin cap
    exact pairSound room hin cap (a.sound hw) (b.sound hw)

end Reader

namespace Writer
instance (priority := low) ofFlat [Flat A] : Writer A where
  write b _ _ := writeSpan b (width (A := A))
  formed _ _ _ := writeSpan_wf ..
  factor := width (A := A) + 1
  sound := by
    intro W b d t x st _ _ _ _ hs hv _
    have run := writeSpan_run (st := st) hs hv
    rw [length] at run
    refine ⟨_, _, run, Nat.le_mul_of_pos_right _ (by omega), rfl, ?_, rfl, fun _ _ => rfl⟩
    exact congrArg (st.outStream ++ ·) (Flat.encode x)

instance pair [a : Writer A] [b : Writer B] : Writer (A × B) where
  write pos d t := .seq (a.write pos d t)
    (b.write (pos + width (A := A)) (d + count (A := A)) t)
  formed _ _ _ := ⟨a.formed .., b.formed ..⟩
  factor := a.factor + b.factor
  sound := by
    intro W pos d t x st hw room hb lt hs hv ha
    change pos + (width (A := A) + width (A := B)) ≤ t at lt
    change Span pos (fields x.1 ++ fields x.2) st.env at hs
    change ∀ n ∈ fields x.1 ++ fields x.2, n < W at hv
    change Slice d (arrays x.1 ++ arrays x.2) st.heap at ha
    obtain ⟨hl, hr⟩ := Span.append.mp hs
    rw [length] at hr
    obtain ⟨mid, i, er, ec, ei, eo, eh, ef⟩ :=
      a.sound (t := t) (x := x.1) hw room hb (by omega) hl
        (fun _ h => hv _ (List.mem_append_left _ h)) ha.left
    have right := ha.right
    rw [blocks, ← eh] at right
    have sp : Span (pos + width (A := A)) (fields x.2) mid.env := by
      intro j hj
      refine (ef _ ?_).trans (hr j hj)
      rw [length] at hj
      omega
    obtain ⟨out, j, rr, rc, ri, ro, rh, rf⟩ :=
      b.sound (st := mid) (t := t) (x := x.2) hw (by rwa [eh]) (by rwa [eh])
        (by omega) sp (fun _ h => hv _ (List.mem_append_right _ h)) right
    refine ⟨out, i + j, .seq er rr, ?_, ri.trans ei, ?_, rh.trans eh,
      fun i h => (rf i h).trans (ef i h)⟩
    · change _ ≤ _ * (heapWords (arrays x.1 ++ arrays x.2) + 1)
      rw [Nat.add_mul, show heapWords (arrays x.1 ++ arrays x.2) =
          heapWords (arrays x.1) + heapWords (arrays x.2) by simp [heapWords]]
      exact Nat.add_le_add (ec.trans (Nat.mul_le_mul_left _ (by omega)))
        (rc.trans (Nat.mul_le_mul_left _ (by omega)))
    · change _ = st.outStream ++ (words x.1 ++ words x.2)
      rw [ro, eo, List.append_assoc]

end Writer
end MachineKit.Control
