import MachineKit.HandleHeap
import MachineKit.HandleLookup

/-! Route the existing direct implementation through a fixed number of
input handles. Newly allocated blocks keep consecutive logical numbers.
In a scoped computation, the same gap is valid on entry and exit. -/

namespace MachineKit.Control.Handles
open Formalgo.Lib.IR

/-- Translate a procedure-free body. Only heap accesses perform a lookup. -/
def route (n : Nat) : Stmt → Stmt
  | .skip => .skip
  | .seq l r => .seq (route n l) (route n r)
  | .setVar d e => .setVar (reg d) (liftExpr e)
  | .alloc d l v => .seq (.alloc scratch (liftExpr l) (liftExpr v))
      (.setVar (reg d) (.bin .sub (.var scratch) (.var gap)))
  | .load d b i => .seq (resolve n (liftExpr b))
      (.load (reg d) (.var scratch) (liftExpr i))
  | .store b i v => .seq (resolve n (liftExpr b))
      (.store (.var scratch) (liftExpr i) (liftExpr v))
  | .lenOf d b => .seq (resolve n (liftExpr b)) (.lenOf (reg d) (.var scratch))
  | .ifThenElse c l r => .ifThenElse (liftExpr c) (route n l) (route n r)
  | .whileLoop c body => .whileLoop (liftExpr c) (route n body)
  | .call _ _ _ => .skip
  | .withArena body => .withArena (route n body)
  | .readIn d => .readIn (reg d)
  | .writeOut v => .writeOut (liftExpr v)

theorem route_formed (n : Nat) (p : Stmt) : (route n p).wfCalls [] := by
  induction p <;> simp_all [route, Stmt.wfCalls, resolve_formed]

variable {W n k : Nat} {p : Stmt} {s t u : State}

/-- Count new blocks, including allocations of empty arrays. -/
theorem heap_length (h : Exec [] W p s u k) :
    s.heap.length ≤ u.heap.length ∧ u.heap.length ≤ s.heap.length + k := by
  induction h <;> (try simp only [List.length_append, List.length_singleton,
    List.length_set, List.length_take]) <;> try omega
  case call => simp_all

private theorem scratch_value {v : Nat} (t : State) (lt : v < W) :
    evalExpr W (t.env.set scratch v) (.var scratch) = some v := by
  simp [evalExpr, lt]

private theorem pick {e : Expr} {b : Nat} {a : Array Nat}
    (h : View n s t) (one : 1 < W) (room : t.heap.length < W)
    (he : evalExpr W s.env e = some b) (ok : s.heap[b]? = some a) :
    let i := address n t.env b
    let r := { t with env := t.env.set scratch i }
    ∃ j, Exec [] W (resolve n (liftExpr e)) t r j ∧
      View n s r ∧ Frame t r ∧ evalExpr W r.env (.var scratch) = some i ∧
      r.heap[i]? = some a ∧ j ≤ n + 1 := by
  have hb : b < s.heap.length := (List.getElem?_eq_some_iff.mp ok).choose
  have lt := Nat.lt_trans (h.address_lt hb) room
  have hn : n ≤ W := by have := h.size; have := h.base; omega
  obtain ⟨j, exec, bound⟩ := resolve_exec one hn (h.eval he) lt
  exact ⟨j, exec, h.setScratch _, Frame.setScratch _ _, scratch_value _ lt,
    (h.block b).trans ok, bound⟩

private theorem keep {a b c : State} (h : Frame a b) (he : c.env = b.env) :
    Frame a c := by
  constructor
  · exact he ▸ h.offset
  · intro i
    rw [he, h.pointers]

private theorem allocation {d : Var} {l v : Expr} {len init : Nat}
    (view : View n s t) (room : t.heap.length < W)
    (hl : evalExpr W s.env l = some len) (hv : evalExpr W s.env v = some init) :
    let out := { s with
      env := s.env.set d s.heap.length
      heap := s.heap ++ [Array.replicate len init] }
    ∃ r j, Exec [] W (route n (.alloc d l v)) t r j ∧
      View n out r ∧ Frame t r ∧ j ≤ (n+2) * (len+1) := by
  let i := t.heap.length
  let mid := { t with env := t.env.set scratch i, heap := t.heap ++ [Array.replicate len init] }
  have raw := Exec.alloc (procs := []) (dst := scratch) t (view.eval hl) (view.eval hv) room
  have hm : View n {s with heap := s.heap ++ [Array.replicate len init]} mid :=
    (view.append _).setScratch _
  have fr : Frame t mid := keep (Frame.setScratch t i) rfl
  have addr : evalExpr W mid.env (.bin .sub (.var scratch) (.var gap)) = some s.heap.length := by
    have a : mid.env scratch = t.heap.length := Env.set_self t.env scratch i
    have b : t.env gap ≤ t.heap.length := by have := view.size; omega
    have g : t.env gap < W := by omega
    have sub : t.heap.length - t.env gap = s.heap.length := by rw [view.size]; omega
    simp [evalExpr, evalBinOp, a, fr.offset, room, b, g, sub]
  refine ⟨_, _, .seq raw (.setVar mid addr), hm.setReg d s.heap.length,
    fr.trans (Frame.setReg mid d s.heap.length), ?_⟩
  rw [Nat.add_mul, Nat.two_mul]
  omega

/-- A raw body sees the same logical state. Each command costs at most
a constant depending on the number of live blocks at entry. -/
theorem route_exec (h : Exec [] W p s u k) (one : 1 < W)
    (v : View n s t) (room : t.heap.length + k < W) :
    ∃ r j, Exec [] W (route n p) t r j ∧ View n u r ∧ Frame t r ∧ j ≤ (n+2)*k := by
  induction h generalizing t with
  | skip =>
    exact ⟨_, _, .skip _, v, .refl _, by simp⟩
  | @seq l r s m u a b hl _ left right =>
    obtain ⟨mid, i, hi, vi, fi, wi⟩ := left v (by omega)
    have bound := (heap_length hl).2
    have space : mid.heap.length + b < W := by
      rw [vi.size, fi.offset]
      have := v.size
      omega
    obtain ⟨z, j, hj, vj, fj, wj⟩ := right vi space
    exact ⟨z, _, .seq hi hj, vj, fi.trans fj, by rw [Nat.mul_add]; omega⟩
  | @setVar x _ val s he =>
    exact ⟨_,_, .setVar _ (v.eval he), v.setReg x val, .setReg _ _ _, by simp⟩
  | alloc _ hl hv _ => exact allocation v (by omega) hl hv
  | @load d _ _ _ i a s hb hi ha hj hv =>
    obtain ⟨k, h, vm, fm, he, hm, hk⟩ := pick v one (by omega) hb ha
    refine ⟨_, _, .seq h (.load _ he (vm.eval hi) hm hj hv), vm.setReg d a[i],
      fm.trans (.setReg _ _ _), ?_⟩
    rw [Nat.mul_one]; omega
  | @store _ _ _ b i val a s hb hi hv ha hj =>
    obtain ⟨k, h, vm, fm, he, hm, hk⟩ := pick v one (by omega) hb ha
    have lt : b < s.heap.length := (List.getElem?_eq_some_iff.mp ha).choose
    have stored := vm.store lt (a.set i val)
    rw [fm.same] at stored
    refine ⟨_, _, .seq h (.store _ he (vm.eval hi) (vm.eval hv) hm hj),
      stored, keep fm rfl, ?_⟩
    rw [Nat.mul_one]; omega
  | @lenOf d _ _ a _ hb ha hs =>
    obtain ⟨k, h, vm, fm, he, hm, hk⟩ := pick v one (by omega) hb ha
    refine ⟨_, _, .seq h (.lenOf _ he hm hs), vm.setReg d a.size,
      fm.trans (.setReg _ _ _), ?_⟩
    rw [Nat.mul_one]; omega
  | ifTrue he hv _ ih =>
    obtain ⟨z,j,run,hv',f,w⟩ := ih v (by omega)
    exact ⟨_,_, .ifTrue (v.eval he) hv run, hv', f, by rw [Nat.mul_add,Nat.mul_one]; omega⟩
  | ifFalse he _ ih =>
    obtain ⟨z,j,run,hv,f,w⟩ := ih v (by omega)
    exact ⟨_,_, .ifFalse (v.eval he) run, hv, f, by rw [Nat.mul_add,Nat.mul_one]; omega⟩
  | whileFalse he =>
    exact ⟨_,_, .whileFalse (v.eval he), v, .refl _, by simp⟩
  | @whileTrue _ _ _ _ _ _ a b he hv hl _ left right =>
    obtain ⟨mid, i, hi, vi, fi, wi⟩ := left v (by omega)
    have bound := (heap_length hl).2
    have space : mid.heap.length + b < W := by
      rw [vi.size, fi.offset]
      have := v.size
      omega
    obtain ⟨z, j, hj, vj, fj, wj⟩ := right vi space
    refine ⟨_, _, .whileTrue (v.eval he) hv hi hj, vj, fi.trans fj, ?_⟩
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  | call hp _ _ _ _ _ _ => simp at hp
  | withArena exec ih =>
    obtain ⟨z,j,run,last,f,w⟩ := ih v (by omega)
    exact ⟨_,_, .withArena run, v.arena last f (heap_length exec).1, keep f rfl,
      by rw [Nat.mul_add,Nat.mul_one]; omega⟩
  | @readIn d x xs s hi hx =>
    have a := v.setReg d x
    refine ⟨_,_, .readIn _ (v.input.trans hi) hx, ?_, keep (Frame.setReg t d x) rfl, by simp⟩
    exact ⟨a.vars,rfl,a.output,a.base,a.size,a.unique,a.block⟩
  | writeOut s he =>
    refine ⟨_,_, .writeOut _ (v.eval he), ?_, keep (Frame.refl t) rfl, by simp⟩
    exact ⟨v.vars,v.input,congrArg (· ++ _) v.output,v.base,v.size,v.unique,v.block⟩

end MachineKit.Control.Handles
