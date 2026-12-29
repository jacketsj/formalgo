import MachineKit.Codec

/-! Stream a list into a freshly allocated array, with its length as the
sole live local field. -/

namespace MachineKit.Control
open Formalgo.Lib.IR Layout

namespace ReadList

private def body (b : Nat) : Stmt :=
  .seq (.readIn (b + 3))
    (.seq (.store (.var (b + 1)) (.var (b + 2)) (.var (b + 3)))
      (.setVar (b + 2) (.bin .add (.var (b + 2)) (.lit 1))))

def loop (b : Nat) : Stmt :=
  .whileLoop (.bin .less (.var (b + 2)) (.var b)) (body b)

@[simp] theorem loop_wf (b : Nat) : (loop b).wfCalls [] := by
  simp [loop, body, Stmt.wfCalls]

def read (b : Nat) : Stmt :=
  .seq (.readIn b)
    (.seq (.alloc (b + 1) (.var b) (.lit 0))
      (.seq (.setVar (b + 2) (.lit 0)) (loop b)))

private theorem encoding (xs : List Nat) : words xs = xs.length :: xs := by
  change xs.length :: xs.flatMap (fun n => [n]) = _
  simp

/-- The initialized prefix grows by one cell per iteration. The remaining
cells are still zero, and the heap before the owned array is untouched. -/
theorem loop_sound {W b : Nat} (heap : FullHeap) (done todo rest : List Nat)
    (env : Env) (output : List Nat) (hw : 1 < W) (hh : heap.length < W)
    (hlen : env b = done.length + todo.length) (hc : done.length + todo.length < W)
    (hblk : env (b + 1) = heap.length) (hidx : env (b + 2) = done.length)
    (hv : ∀ x ∈ todo, x < W) :
    ∃ env', Exec [] W (loop b)
      ⟨env, heap ++ [(done ++ List.replicate todo.length 0).toArray], todo ++ rest, output⟩
      ⟨env', heap ++ [(done ++ todo).toArray], rest, output⟩ (4 * todo.length + 1) ∧
      ∀ i < b + 2, env' i = env i := by
  induction todo generalizing done env with
  | nil =>
    refine ⟨env, ?_, fun _ _ => rfl⟩
    simp only [List.length_nil, List.replicate_zero, List.append_nil, List.nil_append,
      Nat.mul_zero, Nat.zero_add, Nat.add_zero] at *
    apply Exec.whileFalse
    simp [evalExpr, evalBinOp, hlen, hidx, hc, hw]
  | cons x xs ih =>
    let a := (done ++ List.replicate (x :: xs).length 0).toArray
    have hi : done.length < a.size := by simp [a]
    have hnext : done.length + 1 < W := by simp at hc; omega
    have hindex : done.length < W := by omega
    let envRead := env.set (b + 3) x
    let envNext := envRead.set (b + 2) (done.length + 1)
    let start : State := ⟨env, heap ++ [a], (x :: xs) ++ rest, output⟩
    let loaded : State := ⟨envRead, heap ++ [a], xs ++ rest, output⟩
    let updated : State := ⟨envRead, heap ++ [a.set done.length x hi], xs ++ rest, output⟩
    let next : State := ⟨envNext, heap ++ [a.set done.length x hi], xs ++ rest, output⟩
    have hx := hv x (by simp)
    have hread : Exec [] W (.readIn (b + 3)) start loaded 1 :=
      Exec.readIn start rfl hx
    have he (i : Nat) (h : i ≤ b + 2) : envRead i = env i :=
      Env.set_ne _ _ (by omega)
    have hstore : Exec [] W (.store (.var (b + 1)) (.var (b + 2)) (.var (b + 3)))
        loaded updated 1 := by
      have h := Exec.store (procs := []) (W := W) (b := heap.length)
        (idx := done.length) (v := x) (a := a)
        (blkE := .var (b + 1)) (idxE := .var (b + 2)) (valE := .var (b + 3))
        loaded
        (by simp [evalExpr, loaded, he (b + 1) (by omega), hblk, hh])
        (by simp [evalExpr, loaded, he (b + 2) (by omega), hidx, hindex])
        (by simp [evalExpr, loaded, envRead, hx])
        (by simp [loaded])
        hi
      simpa [loaded, updated, List.set_append_right] using h
    have hinc : Exec [] W (.setVar (b + 2) (.bin .add (.var (b + 2)) (.lit 1)))
        updated next 1 := by
      apply Exec.setVar
      simp [evalExpr, evalBinOp, updated, he (b + 2) (by omega), hidx, hindex, hw, hnext]
    have hbody : Exec [] W (body b) start next 3 :=
      Exec.seq hread (Exec.seq hstore hinc)
    have hkeep (i : Nat) (h : i < b + 2) : envNext i = env i := by
      simp [envNext, he i (by omega), Env.set_ne _ _ (by omega : i ≠ b + 2)]
    have harray : a.set done.length x hi =
        ((done ++ [x]) ++ List.replicate xs.length 0).toArray := by
      simp [a, List.replicate_succ, List.set_append_right, List.append_assoc]
    obtain ⟨final, hloop, hfinal⟩ :=
      ih (done ++ [x]) envNext
        (by rw [hkeep b (by omega), hlen]; simp; omega)
        (by simp at hc ⊢; omega)
        (by rw [hkeep (b + 1) (by omega), hblk])
        (by simp [envNext])
        (fun v hv' => hv v (List.mem_cons_of_mem _ hv'))
    have hloop' : Exec [] W (loop b) next
        ⟨final, heap ++ [(done ++ (x :: xs)).toArray], rest, output⟩ (4 * xs.length + 1) := by
      simpa [next, harray, List.append_assoc] using hloop
    refine ⟨final, ?_, fun i h => (hfinal i h).trans (hkeep i h)⟩
    have hguard : evalExpr W start.env (.bin .less (.var (b + 2)) (.var b)) = some 1 := by
      have hlt : done.length < done.length + (xs.length + 1) := by omega
      simp only [List.length_cons] at hc hlen
      simp [evalExpr, evalBinOp, start, hidx, hlen, hindex, hc, hw, hlt]
    have hrun := Exec.whileTrue hguard (by decide) hbody hloop'
    simpa [loop, start, a, List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hrun

instance : Reader (List Nat) where
  read := read
  formed b := by simp [read, loop, body, Stmt.wfCalls]
  factor := 5
  sound := by
    intro W b xs st rest hw hh hin hv
    change st.heap.length + 1 < W at hh
    rw [encoding] at hin hv
    have hlen := hv xs.length (by simp)
    have hzero : 0 < W := by omega
    have hheap : st.heap.length < W := by omega
    let loaded := { st with env := st.env.set b xs.length, inStream := xs ++ rest }
    let allocated := { loaded with
      env := loaded.env.set (b + 1) st.heap.length
      heap := st.heap ++ [Array.replicate xs.length 0] }
    let initialized := { allocated with env := allocated.env.set (b + 2) 0 }
    have hread : Exec [] W (.readIn b) st loaded 1 :=
      Exec.readIn st hin hlen
    have halloc : Exec [] W (.alloc (b + 1) (.var b) (.lit 0)) loaded allocated
        (xs.length + 1) := by
      apply Exec.alloc
      · simp [evalExpr, loaded, hlen]
      · simp [evalExpr, hzero]
      · exact hheap
    have hinit : Exec [] W (.setVar (b + 2) (.lit 0)) allocated initialized 1 := by
      apply Exec.setVar
      simp [evalExpr, hzero]
    obtain ⟨env', hloop, hkeep⟩ :=
      loop_sound (b := b) st.heap [] xs rest initialized.env st.outStream hw hheap
        (by simp [initialized, allocated, loaded, Env.set])
        (by simpa using hlen)
        (by simp [initialized, allocated, Env.set])
        (by simp [initialized])
        (fun v h => hv v (List.mem_cons_of_mem _ h))
    let final : State := ⟨env', st.heap ++ [xs.toArray], rest, st.outStream⟩
    have hrun : Exec [] W (loop b) initialized final (4 * xs.length + 1) := by
      simpa [final, initialized, allocated, loaded] using hloop
    refine ⟨final, 1 + (xs.length + 1 + (1 + (4 * xs.length + 1))),
      Exec.seq hread (Exec.seq halloc (Exec.seq hinit hrun)), ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rw [encoding]; simp; omega
    · intro i hi
      rw [show final.env i = env' i from rfl, hkeep i (by omega)]
      simp [initialized, allocated, loaded, Env.set, show i ≠ b by omega,
        show i ≠ b+1 by omega, show i ≠ b+2 by omega]
    · apply Span.singleton.mpr
      change env' b = xs.length
      rw [hkeep b (by omega)]
      simp [initialized, allocated, loaded, Env.set]
    · change ∀ n ∈ [xs.length], n < W
      simpa using hlen
    · intro a ha n hn
      change a ∈ [xs.toArray] at ha
      have he := List.mem_singleton.mp ha
      subst a
      exact hv n (List.mem_cons_of_mem _ (by simpa using hn))

end ReadList
end MachineKit.Control
