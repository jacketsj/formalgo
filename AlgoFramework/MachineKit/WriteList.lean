import MachineKit.Codec
import MachineKit.Table

/-! Emit a list's encoded length and payload by scanning its owned block. -/
namespace MachineKit.Control
open Formalgo.Lib.IR Layout

private def listBody (d t : Nat) : Stmt :=
  .seq (.load (t + 1) (.lit d) (.var t))
    (.seq (.writeOut (.var (t + 1))) (.setVar t (.bin .add (.var t) (.lit 1))))

def listLoop (b d t : Nat) : Stmt :=
  .whileLoop (.bin .less (.var t) (.var b)) (listBody d t)

@[simp] theorem listLoop_wf (b d t : Nat) : (listLoop b d t).wfCalls [] := by
  simp [listLoop, listBody, Stmt.wfCalls]

private def listWrite (b d t : Nat) : Stmt :=
  .seq (.writeOut (.var b)) (.seq (.setVar t (.lit 0)) (listLoop b d t))

theorem listLoop_run {W b d t : Nat} {xs : List Nat}
    (hb : b < t) (hd : d < W) (hw : 1 < W) (hlen : xs.length < W)
    (hv : ∀ v ∈ xs, v < W) (consumed rest : List Nat) (hsplit : xs = consumed ++ rest)
    (st : State) (hcounter : st.env t = consumed.length) (hsize : st.env b = xs.length)
    (harr : st.heap[d]? = some xs.toArray) :
    ∃ out, Exec [] W (listLoop b d t) st out (4 * rest.length + 1) ∧
      out.inStream = st.inStream ∧ out.outStream = st.outStream ++ rest ∧
      out.heap = st.heap ∧ ∀ i < t, out.env i = st.env i := by
  induction rest generalizing consumed st with
  | nil =>
    have hfull : consumed.length = xs.length := by rw [hsplit]; simp
    have hguard : evalExpr W st.env (.bin .less (.var t) (.var b)) = some 0 := by
      simp [evalExpr, evalBinOp, hcounter, hsize, hfull, hlen, hw]
    exact ⟨st, Exec.whileFalse hguard, rfl, by simp, rfl, fun _ _ => rfl⟩
  | cons x rest ih =>
    have hlt : consumed.length < xs.length := by rw [hsplit]; simp
    have hnext : consumed.length + 1 < W := by omega
    have hp : consumed.length < W := hlt.trans hlen
    have hx : x < W := hv x (by rw [hsplit]; simp)
    have hget : xs[consumed.length]? = some x := by
      rw [hsplit, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hidx : consumed.length < xs.toArray.size := by simpa using hlt
    have hvalue : xs.toArray[consumed.length] = x := by
      simpa using (List.getElem?_eq_some_iff.mp hget).2
    let loaded := { st with env := st.env.set (t + 1) x }
    let written := { loaded with outStream := st.outStream ++ [x] }
    let next := { written with env := written.env.set t (consumed.length + 1) }
    have hguard : evalExpr W st.env (.bin .less (.var t) (.var b)) = some 1 := by
      simp [evalExpr, evalBinOp, hcounter, hsize, hlt, hp, hlen, hw]
    have hload : Exec [] W (.load (t + 1) (.lit d) (.var t)) st loaded 1 := by
      have he := Exec.load (procs := []) (W := W) (dst := t + 1) (blkE := .lit d)
        (idxE := .var t) st (by simp [evalExpr, hd]) (by simp [evalExpr, hcounter, hp])
        harr hidx (by rw [hvalue]; exact hx)
      simpa only [hvalue, loaded] using he
    have hwrite : Exec [] W (.writeOut (.var (t + 1))) loaded written 1 :=
      Exec.writeOut loaded (by simp [loaded, evalExpr, hx])
    have hinc : Exec [] W (.setVar t (.bin .add (.var t) (.lit 1))) written next 1 := by
      apply Exec.setVar
      simp [written, loaded, evalExpr, evalBinOp, hcounter, hp, hw, hnext]
    have hbnext : next.env b = xs.length := by
      simp [next, written, loaded, Env.set_ne _ _ (Nat.ne_of_lt hb),
        Env.set_ne _ _ (by omega : b ≠ t + 1), hsize]
    obtain ⟨out, hr, hi, ho, hh, hf⟩ := ih (consumed ++ [x])
      (by simpa [List.append_assoc] using hsplit) next (by simp [next]) hbnext harr
    have hrun : Exec [] W (listLoop b d t) st out (1 + (1 + (1 + 1)) + (4 * rest.length + 1)) :=
      Exec.whileTrue hguard (by decide : 1 ≠ 0) (Exec.seq hload (Exec.seq hwrite hinc)) hr
    refine ⟨out, ?_, hi, ?_, hh, ?_⟩
    · convert hrun using 1
      simp [Nat.mul_succ]
      omega
    · simpa [next, written, List.append_assoc] using ho
    · intro j hj
      rw [hf j hj]
      simp [next, written, loaded, Env.set_ne _ _ (Nat.ne_of_lt hj),
        Env.set_ne _ _ (by omega : j ≠ t + 1)]

private theorem words_list (xs : List Nat) : words xs = xs.length :: xs := by
  change xs.length :: xs.flatMap (fun x => [x]) = xs.length :: xs
  simp

/-- The encoder uses two scratch variables and a linear number of IR steps. -/
instance listWriter : Writer (List Nat) where
  write := listWrite
  formed b d t := by simp [listWrite, listLoop, listBody, Stmt.wfCalls]
  factor := 4
  sound := by
    intro W b d t xs st hw hspace hbounded hscratch hspan hfits hslice
    have hb : b < t := by change b + 1 ≤ t at hscratch; omega
    have harr : st.heap[d]? = some xs.toArray := hslice.singleton
    have hd : d < W := ((List.getElem?_eq_some_iff.mp harr).1).trans hspace
    have hlen : xs.length < W := hfits _ List.mem_cons_self
    have hsize : st.env b = xs.length := Span.singleton.mp hspan
    have hv : ∀ v ∈ xs, v < W := fun v h =>
      hbounded xs.toArray (List.mem_of_getElem? harr) v (by simpa using h)
    let written := { st with outStream := st.outStream ++ [xs.length] }
    let entered := { written with env := written.env.set t 0 }
    have hwrite : Exec [] W (.writeOut (.var b)) st written 1 :=
      Exec.writeOut st (by simp [evalExpr, hsize, hlen])
    have hinit : Exec [] W (.setVar t (.lit 0)) written entered 1 :=
      Exec.setVar written (by simp [evalExpr, show 0 < W by omega])
    obtain ⟨out, hr, hi, ho, hh, hf⟩ := listLoop_run hb hd hw hlen hv [] xs (by simp) entered
      (by simp [entered]) (by simp [entered, written, Env.set_ne _ _ (Nat.ne_of_lt hb), hsize]) harr
    refine ⟨out, _, Exec.seq hwrite (Exec.seq hinit hr), ?_, hi, ?_, hh, ?_⟩
    · change 1 + (1 + (4 * xs.length + 1)) ≤ 4 * (heapWords [xs.toArray] + 1)
      simp [heapWords]
      omega
    · simpa [entered, written, words_list, List.append_assoc] using ho
    · intro j hj
      rw [hf j hj]
      simp [entered, written, Env.set_ne _ _ (Nat.ne_of_lt hj)]

end MachineKit.Control
