import MachineKit.Rows
import MachineKit.ReadList
import MachineKit.WriteList
import MachineKit.Loader

/-! A row codec writes the logical list length and scans the packed payload.
Decoding calculates the payload length once, then reuses the ordinary array
loader's verified payload loop. -/
namespace MachineKit.Control
open Formalgo.Lib.IR Layout

private def rowWrite (b d t : Nat) : Stmt :=
  .seq (.writeOut (.var b)) (.seq (.setVar t (.lit 0)) (listLoop (b + 1) d t))

/-- The already packed rows need only a single payload pass on output. -/
instance rowsWriter {A B : Type} [Formalgo.Code A Nat] [Formalgo.Code B Nat] :
    Writer (List (A × B)) where
  write := rowWrite
  formed _ _ _ := by simp [rowWrite, Stmt.wfCalls]
  factor := 4
  sound := by
    intro W b d t xs st hw hspace hbounded hscratch hspan hfits hslice
    let payload := (MachineKit.Control.rows xs).2
    change b + 2 ≤ t at hscratch
    have hbt' : b + 1 < t := by omega
    have hs : Span b [xs.length, payload.length] st.env := hspan
    obtain ⟨hsize, hp⟩ := Span.cons.mp hs
    have hplen := Span.singleton.mp hp
    have harr : st.heap[d]? = some payload.toArray := hslice.singleton
    have hd : d < W := ((List.getElem?_eq_some_iff.mp harr).1).trans hspace
    have hlen : xs.length < W := hfits _ List.mem_cons_self
    have hcap : payload.length < W := hfits _ (by
      change payload.length ∈ [xs.length, payload.length]
      simp)
    have hv : ∀ v ∈ payload, v < W := fun v h =>
      hbounded payload.toArray (List.mem_of_getElem? harr) v (by simpa using h)
    let written := { st with outStream := st.outStream ++ [xs.length] }
    let entered := { written with env := written.env.set t 0 }
    have hwrite : Exec [] W (.writeOut (.var b)) st written 1 :=
      Exec.writeOut st (by simp [evalExpr, hsize, hlen])
    have hinit : Exec [] W (.setVar t (.lit 0)) written entered 1 :=
      Exec.setVar written (by simp [evalExpr, show 0 < W by omega])
    obtain ⟨out, hr, hi, ho, hh, hf⟩ :=
      listLoop_run hbt' hd hw hcap hv [] payload (by simp) entered
        (by simp [entered]) (by simp [entered, written, Env.set_ne _ _ (Nat.ne_of_lt hbt'), hplen])
        harr
    refine ⟨out, _, Exec.seq hwrite (Exec.seq hinit hr), ?_, hi, ?_, hh, ?_⟩
    · change 1 + (1 + (4 * payload.length + 1)) ≤ 4 * (heapWords [payload.toArray] + 1)
      simp [heapWords]
      omega
    · simpa [entered, written, words_rows, payload, List.append_assoc] using ho
    · intro j hj
      rw [hf j hj]
      simp [entered, written, Env.set_ne _ _ (Nat.ne_of_lt hj)]

private def rowRead (w b : Nat) : Stmt :=
  .seq (.readIn b)
    (.seq (.setVar (b + 1) (.bin .mul (.lit w) (.var b)))
      (.seq (.alloc (b + 2) (.var (b + 1)) (.lit 0))
        (.seq (.setVar (b + 3) (.lit 0)) (ReadList.loop (b + 1)))))

/-- Decode the logical length, allocate the encoded payload, and consume its words. -/
instance rowsLoader {A B : Type} [Layout A] [Layout B] [Formalgo.Code A Nat]
    [Formalgo.Code B Nat] [Layout.Flat A] [Layout.Flat B] : Loader (List (A × B)) where
  read := rowRead (width (A := A × B))
  formed _ := by simp [rowRead, Stmt.wfCalls]
  reserve := width (A := A × B)
  factor := 5
  sound := by
    intro W b xs st rest hw hreserve hwords hh hin hv
    let payload := (MachineKit.Control.rows xs).2
    change st.heap.length + 1 < W at hh
    have hheap : st.heap.length < W := by omega
    have hzero : 0 < W := by omega
    rw [words_rows] at hin hv hwords
    have hlen := hv xs.length List.mem_cons_self
    have hwords' : (xs.length :: payload).length < W := hwords
    have hcap : payload.length < W := by simp only [List.length_cons] at hwords'; omega
    have hmul : payload.length = width (A := A × B) * xs.length := length_payload xs
    have hmulCap : width (A := A × B) * xs.length < W := hmul ▸ hcap
    let loaded := { st with env := st.env.set b xs.length, inStream := payload ++ rest }
    let counted := { loaded with env := loaded.env.set (b + 1) payload.length }
    let allocated := { counted with
      env := counted.env.set (b + 2) st.heap.length
      heap := st.heap ++ [Array.replicate payload.length 0] }
    let initialized := { allocated with env := allocated.env.set (b + 3) 0 }
    have hread : Exec [] W (.readIn b) st loaded 1 := Exec.readIn st hin hlen
    have hcount : Exec [] W (.setVar (b + 1) (.bin .mul (.lit (width (A := A × B))) (.var b)))
        loaded counted 1 := by
      apply Exec.setVar
      simp [evalExpr, evalBinOp, loaded, hreserve, hlen, hmul, hmulCap]
    have halloc : Exec [] W (.alloc (b + 2) (.var (b + 1)) (.lit 0)) counted allocated
        (payload.length + 1) := by
      apply Exec.alloc
      · simp [evalExpr, counted, hcap]
      · simp [evalExpr, hzero]
      · exact hheap
    have hinit : Exec [] W (.setVar (b + 3) (.lit 0)) allocated initialized 1 :=
      Exec.setVar allocated (by simp [evalExpr, hzero])
    obtain ⟨env', hloop, hkeep⟩ := ReadList.loop_sound (b := b + 1) st.heap [] payload rest
      initialized.env st.outStream hw hheap
      (by simp [initialized, allocated, counted, Env.set])
      (by simpa using hcap)
      (by simp [initialized, allocated, Env.set])
      (by simp [initialized])
      (fun v h => hv v (List.mem_cons_of_mem _ h))
    let final : State := ⟨env', st.heap ++ [payload.toArray], rest, st.outStream⟩
    have hrun : Exec [] W (ReadList.loop (b + 1)) initialized final (4 * payload.length + 1) := by
      simpa [final, initialized, allocated, counted, loaded] using hloop
    refine ⟨final, _, Exec.seq hread (Exec.seq hcount (Exec.seq halloc (Exec.seq hinit hrun))),
      ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rw [words_rows]
      change 1 + (1 + (payload.length + 1 + (1 + (4 * payload.length + 1)))) ≤
        5 * ((xs.length :: payload).length + 1)
      simp only [List.length_cons]
      omega
    · intro j hj
      rw [show final.env j = env' j from rfl, hkeep j (by omega)]
      simp [initialized, allocated, counted, loaded, Env.set, show j ≠ b by omega,
        show j ≠ b+1 by omega, show j ≠ b+2 by omega, show j ≠ b+3 by omega]
    · change Span b [xs.length, payload.length] env'
      refine Span.cons.mpr ⟨?_, Span.singleton.mpr ?_⟩
      · rw [hkeep b (by omega)]
        simp [initialized, allocated, counted, loaded, Env.set]
      · rw [hkeep (b + 1) (by omega)]
        simp [initialized, allocated, counted, Env.set]
    · change ∀ n ∈ [xs.length, payload.length], n < W
      simp [hlen, hcap]
    · intro a ha n hn
      change a ∈ [payload.toArray] at ha
      have he := List.mem_singleton.mp ha
      subst a
      exact hv n (List.mem_cons_of_mem _ (by simpa using hn))

end MachineKit.Control
