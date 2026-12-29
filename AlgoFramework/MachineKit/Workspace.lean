import Engine.Workspace
import MachineKit.Assign

/-! Scoped workspace lowers to an arena. The body sees a product with the
newly allocated list as its final component, and the original arrays remain
outside the arena's allocation. -/
namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

namespace Workspace

private def scratch (width : Nat) (len init : Expr) : Nat :=
  max (width + 1) (max len.maxVar init.maxVar)

/-- Save both arguments before updating the original register layout. -/
def allocate (width : Nat) (len init : Expr) : Stmt :=
  let base := scratch width len init
  .seq (moveSpan base [len, init])
    (.seq (.alloc (base + 2) (.var base) (.var (base + 1))) (.setVar width (.var base)))

@[simp] theorem allocate_formed (width : Nat) (len init : Expr) :
    (allocate width len init).wfCalls [] := by
  simp [allocate, Stmt.wfCalls]

variable {A B : Type} [Layout A] [Layout B] {limit : Nat}

/-- Allocation appends exactly one block, recording its length in the
new field while preserving the original represented value. -/
theorem allocate_sound_from {R : Rep A} {f g : A → Nat} (len : Scalar R f)
    (init : Scalar R g) (represented : ∀ {W x st}, R W x st → Resident limit W x st)
    (space : count (A := A) ≤ limit)
    {W : Nat} {x : A} {st : State} (h : R W x st) :
    ∃ st', Exec [] W (allocate (width (A := A)) len.expr init.expr) st st' (f x + 5) ∧
      Resident limit W (x, List.replicate (f x) (g x)) st' := by
  have hr := represented h
  let base := scratch (width (A := A)) len.expr init.expr
  have hlo : width (A := A) + 1 ≤ base := le_max_left _ _
  have hlen := len.bound h
  have hinit := init.bound h
  have he : evalExprs W st.env [len.expr, init.expr] = some [f x, g x] := by
    simp [evalExprs, len.sound h, init.sound h]
  obtain ⟨mid, hm, hs, hi, hh, ho, hf⟩ := moveSpan_run (dst := base) he (by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hl, ht⟩ := Span.cons.mp hs
  have hg := Span.singleton.mp ht
  have hc : st.heap.length = count (A := A) := by rw [hr.heap, Layout.blocks]
  have hspace : st.heap.length + 1 < W := by rw [hc]; have := hr.room; omega
  let allocated := { mid with
    env := mid.env.set (base + 2) mid.heap.length
    heap := mid.heap ++ [Array.replicate (f x) (g x)] }
  have halloc : Exec [] W (.alloc (base + 2) (.var base) (.var (base + 1)))
      mid allocated (f x + 1) := by
    apply Exec.alloc
    · simp [evalExpr, hl, hlen]
    · simp [evalExpr, hg, hinit]
    · rw [hh]; omega
  let out := { allocated with env := allocated.env.set (width (A := A)) (f x) }
  have hset : Exec [] W (.setVar (width (A := A)) (.var base)) allocated out 1 := by
    apply Exec.setVar
    simp [allocated, evalExpr, hl, hlen]
  refine ⟨out, ?_, hr.room, hi.trans hr.input, ho.trans hr.output, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [allocate, base, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using
      Exec.seq hm (Exec.seq halloc hset)
  · change mid.heap ++ [Array.replicate (f x) (g x)] =
      arrays x ++ [(List.replicate (f x) (g x)).toArray]
    rw [hh, hr.heap, List.toArray_replicate]
  · change (mid.heap ++ [Array.replicate (f x) (g x)]).length < W
    simpa [hh] using hspace
  · intro a ha n hn
    change a ∈ mid.heap ++ [Array.replicate (f x) (g x)] at ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [hh] at ha
      exact hr.bounded a ha n hn
    · obtain rfl := List.mem_singleton.mp ha
      have hn' : n ∈ List.replicate (f x) (g x) := by simpa using hn
      exact (List.mem_replicate.mp hn').2 ▸ hinit
  · intro n hn
    change n ∈ fields x ++ [(List.replicate (f x) (g x)).length] at hn
    rw [List.length_replicate] at hn
    rcases List.mem_append.mp hn with hn | hn
    · exact hr.fits n hn
    · exact (List.mem_singleton.mp hn) ▸ hlen
  · have hspan : Span 0 (fields (x, List.replicate (f x) (g x))) out.env := by
      change Span 0 (fields x ++ [(List.replicate (f x) (g x)).length]) out.env
      rw [List.length_replicate]
      refine Span.append.mpr ⟨?_, ?_⟩
      · intro j hj
        have hlt : j < width (A := A) := by simpa only [Layout.length] using hj
        have hkeep := hf j (Or.inl (by omega))
        simpa [out, allocated, Nat.zero_add, Env.set_ne _ _ (Nat.ne_of_lt hlt),
          Env.set_ne _ _ (by omega : j ≠ base + 2), hkeep] using hr.values j hj
      · rw [Nat.zero_add, Layout.length, Span.singleton]
        exact Env.set_self ..
    intro j hj
    simpa only [Nat.zero_add] using hspan j hj

/-- Allocation for two cap-preserving scalar arguments. -/
theorem allocate_sound {f g : A → Nat} (len : Scalar (ready A limit) f)
    (init : Scalar (ready A limit) g) (space : count (A := A) ≤ limit)
    {W : Nat} {x : A} {st : State} (hr : Resident limit W x st) :
    ∃ st', Exec [] W (allocate (width (A := A)) len.expr init.expr) st st' (f x + 5) ∧
      Resident limit W (x, List.replicate (f x) (g x)) st' :=
  allocate_sound_from len init id space hr

/-- Release the final scratch block while retaining exactly the output
value's owned arrays and register fields. -/
theorem release {W : Nat} {x : A} {y : B} {xs : List Nat} {st last : State}
    (start : Resident limit W x st) (finish : Resident limit W (y, xs) last)
    (same : count (A := A) = count (A := B)) :
    Resident limit W y { last with heap := last.heap.take st.heap.length } := by
  have hn : st.heap.length = (arrays y).length := by
    rw [start.heap, Layout.blocks, Layout.blocks, same]
  have hh : last.heap.take st.heap.length = arrays y := by
    rw [hn, finish.heap]
    exact List.take_append_length
  refine ⟨finish.room, finish.input, finish.output, hh, ?_, ?_, ?_, ?_⟩
  · rw [hh, ← hn]
    exact start.space
  · intro a ha n hn
    change a ∈ last.heap.take st.heap.length at ha
    exact finish.bounded a (List.mem_of_mem_take ha) n hn
  · intro v hv
    exact finish.fits v (List.mem_append_left [xs.length] hv)
  · intro i hi
    have hspan : Span 0 (fields y ++ [xs.length]) last.env := by
      change Span 0 (fields (y, xs)) last.env
      intro j hj
      simpa only [Nat.zero_add] using finish.values j hj
    simpa only [Nat.zero_add] using (Span.append.mp hspan).1 i hi

end Workspace

namespace Compiled
variable {A B : Type} [Layout A] [Layout B] {limit : Nat}

/-- The abstract initialization cost pays for the concrete allocation and
fixed overhead. The body's own cost factor is preserved under composition. -/
def localArray {f g : A → Nat} {p : Kernel (A × List Nat) (B × List Nat)}
    (len : Scalar (ready A limit) f) (init : Scalar (ready A limit) g)
    (body : Compiled p limit) (same : count (A := A) = count (A := B))
    (space : count (A := A) ≤ limit) : Compiled (Kernel.localArray f g p) limit where
  stmt := .withArena (.seq (Workspace.allocate (width (A := A)) len.expr init.expr) body.stmt)
  formed := ⟨Workspace.allocate_formed .., body.formed⟩
  factor := max 6 body.factor
  sound := by
    intro W x y total st hr hs
    obtain ⟨ys, k, hbody, rfl⟩ := hr
    obtain ⟨mid, ha, hm⟩ := Workspace.allocate_sound len init space hs
    obtain ⟨last, steps, hb, hl, hcost⟩ := body.sound hbody hm
    refine ⟨_, f x + 5 + steps + 1, Exec.withArena (Exec.seq ha hb),
      Workspace.release hs hl same, ?_⟩
    have hfixed : 6 ≤ max 6 body.factor := le_max_left _ _
    have hpos : 1 ≤ max 6 body.factor := (by decide : 1 ≤ 6).trans hfixed
    have hpay : f x ≤ max 6 body.factor * f x := by
      simpa using Nat.mul_le_mul_right (f x) hpos
    have hstep := hcost.trans (Nat.mul_le_mul_right k (le_max_right 6 body.factor))
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

end Compiled
end MachineKit.Control
