import MachineKit.Drift
import MachineKit.IterationBound
import MachineKit.Expansion

/-! A statement-based test may inspect owned arrays before returning a
guard value in the trailing local field. -/

namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

namespace Pass
variable {A B : Type} [Layout A] [Layout B] {limit : Nat}

private theorem pairSpan {W : Nat} {x : A} {v : Nat} {st : State}
    (r : Resident limit W (x, v) st) : Span 0 (fields x ++ [v]) st.env := by
  intro i hi
  rw [Nat.zero_add]
  exact r.values i hi

theorem beforeFlag {W : Nat} {x : A} {v : Nat} {st : State}
    (r : Resident limit W (x, v) st) : Resident limit W x st := by
  refine ⟨r.room, r.input, r.output, ?_, r.space, r.bounded,
    fun n hn => r.fits n (List.mem_append_left _ hn), ?_⟩
  · have hh := r.heap
    change st.heap = arrays x ++ [] at hh
    simpa using hh
  · intro i hi
    simpa only [Nat.zero_add] using (Span.append.mp (pairSpan r)).1 i hi

theorem flagEval {W : Nat} {x : A} {v : Nat} {st : State}
    (r : Resident limit W (x, v) st) :
    evalExpr W st.env (.var (width (A := A))) = some v := by
  have he := Span.singleton.mp (Span.append.mp (pairSpan r)).2
  rw [Nat.zero_add, length] at he
  have hv : v < W := r.fits _ (List.mem_append_right _ (List.mem_singleton_self _))
  simp [evalExpr, he, hv]

private def flagGuard : Guard (fun x : A × Nat => x.2 ≠ 0) (ready (A × Nat) limit) where
  expr := .var (width (A := A))
  sound h := ⟨_, flagEval h, Iff.rfl⟩

private def ignoreFlag (p : Kernel A B) : Kernel (A × Nat) B :=
  ⟨fun x y k => p.run x.1 y k⟩

private def fromFlag {p : Kernel A B} (a : Pass p limit) : Pass (ignoreFlag p) limit where
  stmt := a.stmt
  formed := a.formed
  factor := a.factor
  range := a.range
  sound hp hr := a.sound hp (beforeFlag hr)

/-- Run a stable statement test, then execute the selected pass with the
original input representation. -/
def branchBy {p q : Kernel A B} {g : A → Prop} {flag : A → Nat}
    (test : Compiled (Kernel.act (fun x => (x, flag x))) limit)
    (iff : ∀ x, flag x ≠ 0 ↔ g x) (left : Pass p limit) (right : Pass q limit) :
    Pass (Kernel.branch g p q) limit :=
  let c := Pass.branch flagGuard (fromFlag left) (fromFlag right)
  { stmt := .seq test.stmt c.stmt
    formed := ⟨test.formed, c.formed⟩
    factor := test.factor + c.factor
    range := c.range
    sound := by
      intro W x y k st h hr
      obtain ⟨mid, m, hm, hs, hmCost⟩ := test.sound
        (x := x) (y := (x, flag x)) (k := 1) ⟨rfl, rfl⟩ hr
      have h' : (Kernel.branch (fun x : A × Nat => x.2 ≠ 0)
          (ignoreFlag p) (ignoreFlag q)).run (x, flag x) y k := by
        rcases h with ⟨ht, i, hp, hk⟩ | ⟨hf, i, hq, hk⟩
        · exact Or.inl ⟨(iff x).mpr ht, i, hp, hk⟩
        · exact Or.inr ⟨fun hv => hf ((iff x).mp hv), i, hq, hk⟩
      have hk : 1 ≤ k := by
        rcases h with ⟨_, i, _, rfl⟩ | ⟨_, i, _, rfl⟩ <;> omega
      obtain ⟨out, n, hn, hfinal, hnCost⟩ := c.sound h' hs
      refine ⟨out, m + n, Exec.seq (widen_exec hm (c.range.covers W k)) hn, hfinal, ?_⟩
      have hmBound : m ≤ test.factor := by simpa using hmCost
      have hmBound' := hmBound.trans
        (show test.factor ≤ test.factor * k from by
          simpa using Nat.mul_le_mul_left test.factor hk)
      rw [Nat.add_mul]
      exact Nat.add_le_add hmBound' hnCost }

/-- The loop starts at an already-tested state. Its cost bound reserves
the cost of the initial test. -/
private theorem loopBy_run {p : Kernel A A} {g : A → Prop} {flag : A → Nat}
    (test : Compiled (Kernel.act (fun x => (x, flag x))) limit)
    (iff : ∀ x, flag x ≠ 0 ↔ g x) (c : Pass p limit) {d : Nat}
    (rate : c.range.Rate d) {W x y k st} (h : Kernel.Repeat g p x y k)
    (hr : Resident limit W (x, flag x) st) :
    ∃ out steps, Exec [] (W + d*k)
      (.whileLoop (.var (width (A := A))) (.seq c.stmt test.stmt)) st out steps ∧
      Resident limit (W + d*k) y out ∧
      steps + test.factor ≤ max c.factor (test.factor + 1) * k := by
  have hc : test.factor + 1 ≤ max c.factor (test.factor + 1) := le_max_right _ _
  have hfactor : c.factor ≤ max c.factor (test.factor + 1) := le_max_left _ _
  induction h generalizing W st with
  | @stop x hf =>
    have hz : flag x = 0 := by
      by_contra hne
      exact hf ((iff x).mp hne)
    have hw : W ≤ W + d * 1 := Nat.le_add_right _ _
    refine ⟨st, 1, Exec.whileFalse (widen_eval (hz ▸ flagEval hr) hw),
      (beforeFlag hr).widen hw, ?_⟩
    omega
  | @step x y z i j ht hb htail ih =>
    obtain ⟨mid, m, hm, hs, hmc⟩ := c.sound hb (beforeFlag hr)
    obtain ⟨checked, t, htest, hchecked, htc⟩ := test.sound
      (x := y) (y := (y, flag y)) (k := 1) ⟨rfl, rfl⟩ hs
    let cap := W + d * (1 + i)
    have hle : c.range.eval W i ≤ cap :=
      (c.range.mono le_rfl (Nat.le_add_left _ _)).trans (rate W (1 + i) (by omega))
    obtain ⟨out, n, hn, hfinal, hnc⟩ := ih (hchecked.widen hle)
    have hcap : cap + d * j = W + d * (1 + i + j) := by
      simp [cap, Nat.mul_add, Nat.add_assoc]
    have hw : W ≤ cap + d * j :=
      ((c.range.covers W i).trans hle).trans (Nat.le_add_right _ _)
    have hbody := widen_exec (Exec.seq hm htest) (hle.trans (Nat.le_add_right cap (d * j)))
    refine ⟨out, 1 + (m + t) + n, ?_, ?_, ?_⟩
    · rw [← hcap]
      exact Exec.whileTrue (widen_eval (flagEval hr) hw) ((iff x).mpr ht) hbody hn
    · rw [← hcap]
      exact hfinal
    · have hmBound := hmc.trans (Nat.mul_le_mul_right i hfactor)
      have htBound : t ≤ test.factor := by simpa using htc
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega

/-- Test initially, then refresh the trailing guard after each body
execution. The abstract guard credits pay for these tests. -/
def loopBy {p : Kernel A A} {g : A → Prop} {flag : A → Nat}
    (test : Compiled (Kernel.act (fun x => (x, flag x))) limit)
    (iff : ∀ x, flag x ≠ 0 ↔ g x) (c : Pass p limit) {d : Nat} (rate : c.range.Rate d) :
    Pass (Kernel.loop g p) limit where
  stmt := .seq test.stmt (.whileLoop (.var (width (A := A))) (.seq c.stmt test.stmt))
  formed := ⟨test.formed, c.formed, test.formed⟩
  factor := max c.factor (test.factor + 1)
  range := .linear d
  sound := by
    intro W x y k st h hr
    obtain ⟨mid, m, hm, hs, hmc⟩ := test.sound
      (x := x) (y := (x, flag x)) (k := 1) ⟨rfl, rfl⟩ hr
    obtain ⟨out, n, hn, hfinal, hnc⟩ := loopBy_run test iff c rate h hs
    refine ⟨out, m + n, Exec.seq (widen_exec hm ((Envelope.linear d).covers W k)) hn,
      hfinal, ?_⟩
    have hmBound : m ≤ test.factor := by simpa using hmc
    omega

end Pass

/-! The temporary cap of a test can be larger than its net effect.
The flag is binary, so adding it to the represented state preserves its
size bound whenever the cap exceeds one. -/

private theorem sizeBeforeFlag {A : Type} [Layout A] {n : Nat} {x : A} {v : Nat}
    (h : SizeOK n (x, v)) : SizeOK n x :=
  ⟨fun w hw => h.fits w (List.mem_append_left _ hw),
    fun a ha w hw => h.bounded a (List.mem_append_left _ ha) w hw⟩

private theorem sizeWithFlag {A : Type} [Layout A] {n : Nat} {x : A} {v : Nat}
    (h : SizeOK n x) (hv : v < n) : SizeOK n (x, v) := by
  refine ⟨?_, ?_⟩
  · intro w hw
    change w ∈ fields x ++ [v] at hw
    rcases List.mem_append.mp hw with hl | hr
    · exact h.fits w hl
    · rwa [List.mem_singleton.mp hr]
  · intro a ha w hw
    change a ∈ arrays x ++ [] at ha
    exact h.bounded a (by simpa using ha) w hw

namespace Drift

private def rateAllowance (base d : Nat) : Envelope where
  eval m i := m + base + d * (i + 1)
  mono hm hi := Nat.add_le_add (Nat.add_le_add_right hm base)
    (Nat.mul_le_mul_left d (Nat.add_le_add_right hi 1))
  covers m i := by omega
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    infer_instance

/-- Any body with a linear growth rate admits a drift invariant. Construct
a resident witness with room for the fixed local limit and layout, and
use one extra unit of budget to include zero-work abstract invocations. -/
def ofRate {A : Type} [Layout A] {limit : Nat} {p : Kernel A A}
    (c : Pass p limit) {d : Nat} (rate : c.range.Rate d) : Drift p :=
  let base := limit + count (A := A) + 2
  { invariant := fun _ _ => True
    delta := rateAllowance base d
    start := fun _ => trivial
    step := by
      intro m n x y i _ _ hsize _ hr
      let N := n + base
      let st : State := ⟨fun j => (fields x).getD j 0, arrays x, [], []⟩
      have hs := hsize.widen (Nat.le_add_right n base)
      have hx : Resident limit N x st := by
        refine ⟨?_, rfl, rfl, rfl, ?_, hs.bounded, hs.fits, ?_⟩
        · dsimp [N, base]
          omega
        · change (arrays x).length < N
          rw [blocks]
          dsimp [N, base]
          omega
        · intro j hj
          change (fields x).getD j 0 = (fields x)[j]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      obtain ⟨out, steps, he, hres, hc⟩ := c.sound hr hx
      have hle : c.range.eval N i ≤ n + (rateAllowance base d).eval m i := by
        calc
          _ ≤ c.range.eval N (i + 1) := c.range.mono le_rfl (Nat.le_add_right _ _)
          _ ≤ N + d * (i + 1) := rate N _ (by omega)
          _ ≤ _ := by dsimp [N, rateAllowance]; omega
      exact ⟨hres.sizeOK.widen hle, trivial⟩ }

end Drift

namespace Pass
variable {A B : Type} [Layout A] [Layout B] {limit : Nat}

theorem restoreBinary {W V : Nat} {x : A} {v : Nat} {st mid : State}
    (prior : Resident limit W x st) (r : Resident limit V (x, v) mid) (binary : v ≤ 1) :
    Resident limit W (x, v) mid := by
  have hs := sizeWithFlag prior.sizeOK (binary.trans_lt prior.one)
  refine ⟨prior.room, r.input, r.output, r.heap, ?_, ?_, hs.fits, r.values⟩
  · rw [r.heap]
    change (arrays x ++ []).length < W
    rw [List.append_nil, ← prior.heap]
    exact prior.space
  · rw [r.heap]
    exact hs.bounded

/-- A growing test still leaves the original input values and binary
flag at the old cap. Its temporary envelope is joined with the branch. -/
def branchByPass {p q : Kernel A B} {g : A → Prop} {flag : A → Nat}
    (test : Pass (Kernel.act (fun x => (x, flag x))) limit)
    (iff : ∀ x, flag x ≠ 0 ↔ g x) (binary : ∀ x, flag x ≤ 1)
    (left : Pass p limit) (right : Pass q limit) :
    Pass (Kernel.branch g p q) limit :=
  let c := Pass.branch flagGuard (fromFlag left) (fromFlag right)
  { stmt := .seq test.stmt c.stmt
    formed := ⟨test.formed, c.formed⟩
    factor := test.factor + c.factor
    range := test.range.join c.range
    sound := by
      intro W x y k st h hr
      obtain ⟨mid, m, hm, hs, hmCost⟩ := test.sound
        (x := x) (y := (x, flag x)) (k := 1) ⟨rfl, rfl⟩ hr
      have h' : (Kernel.branch (fun x : A × Nat => x.2 ≠ 0)
          (ignoreFlag p) (ignoreFlag q)).run (x, flag x) y k := by
        rcases h with ⟨ht, i, hp, hk⟩ | ⟨hf, i, hq, hk⟩
        · exact Or.inl ⟨(iff x).mpr ht, i, hp, hk⟩
        · exact Or.inr ⟨fun hv => hf ((iff x).mp hv), i, hq, hk⟩
      have hk : 1 ≤ k := by
        rcases h with ⟨_, i, _, rfl⟩ | ⟨_, i, _, rfl⟩ <;> omega
      obtain ⟨out, n, hn, hfinal, hnCost⟩ := c.sound h' (restoreBinary hr hs (binary x))
      have htest : test.range.eval W 1 ≤ (test.range.join c.range).eval W k :=
        (test.range.mono le_rfl hk).trans (le_max_left _ _)
      have hbranch : c.range.eval W k ≤ (test.range.join c.range).eval W k := le_max_right _ _
      refine ⟨out, m + n, Exec.seq (widen_exec hm htest) (widen_exec hn hbranch),
        hfinal.widen hbranch, ?_⟩
      have hmBound : m ≤ test.factor := by simpa using hmCost
      have hmBound' := hmBound.trans
        (show test.factor ≤ test.factor * k from by
          simpa using Nat.mul_le_mul_left test.factor hk)
      rw [Nat.add_mul]
      exact Nat.add_le_add hmBound' hnCost }

private def testedBody (p : Kernel A A) (flag : A → Nat) : Kernel (A × Nat) (A × Nat) :=
  (ignoreFlag p).thenDo (Kernel.act (fun x => (x, flag x)))

private def testedDrift {p : Kernel A A} {flag : A → Nat}
    (d : Drift p) (binary : ∀ x, flag x ≤ 1) : Drift (testedBody p flag) where
  invariant m x := d.invariant m x.1
  delta := d.delta
  start h := d.start (sizeBeforeFlag h)
  step := by
    intro m n x y i hm hmn hsize hinv hrun
    obtain ⟨z, k, j, hp, hflag, rfl⟩ := hrun
    obtain ⟨rfl, rfl⟩ := hflag
    obtain ⟨hs, hnext⟩ := d.step hm hmn (sizeBeforeFlag hsize) hinv hp
    have hle : n + d.delta.eval m k ≤ n + d.delta.eval m (k + 1) :=
      Nat.add_le_add_left (d.delta.mono le_rfl (Nat.le_add_right k 1)) n
    have hv : flag z < n + d.delta.eval m (k + 1) := by have := binary z; omega
    exact ⟨sizeWithFlag (hs.widen hle) hv, hnext⟩

private def ignoreResultFlag (p : Kernel A (A × Nat)) : Kernel A A :=
  ⟨fun x y k => ∃ v, p.run x (y, v) k⟩

private def finishFlag {p : Kernel A (A × Nat)} (a : Pass p limit) :
    Pass (ignoreResultFlag p) limit where
  stmt := a.stmt
  formed := a.formed
  factor := a.factor
  range := a.range
  sound := by
    intro W x y k st hp hr
    obtain ⟨v, hp'⟩ := hp
    obtain ⟨out, steps, he, hs, hc⟩ := a.sound hp' hr
    exact ⟨out, steps, he, beforeFlag hs, hc⟩

omit [Layout A] in
private theorem testedRepeat {p : Kernel A A} {g : A → Prop} {flag : A → Nat}
    (iff : ∀ x, flag x ≠ 0 ↔ g x) {x y k} (h : Kernel.Repeat g p x y k) :
    ∃ j, Kernel.Repeat (fun x : A × Nat => x.2 ≠ 0) (testedBody p flag)
      (x, flag x) (y, flag y) j ∧ 1 + j ≤ 2 * k := by
  induction h with
  | @stop x hf =>
    exact ⟨1, .stop (fun hv => hf ((iff x).mp hv)), by decide⟩
  | @step x y z i j ht hb htail ih =>
    obtain ⟨j', htail', hj'⟩ := ih
    have hbody : (testedBody p flag).run (x, flag x) (y, flag y) (i + 1) :=
      ⟨y, i, 1, hb, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨1 + (i + 1) + j', .step ((iff x).mpr ht) hbody htail', by omega⟩

omit [Layout A] in
private theorem testedExpansion {p : Kernel A A} {g : A → Prop} {flag : A → Nat}
    (iff : ∀ x, flag x ≠ 0 ↔ g x) :
    Kernel.Expansion (Kernel.loop g p)
      (ignoreResultFlag ((Kernel.act (fun x => (x, flag x))).thenDo
        (Kernel.loop (fun x : A × Nat => x.2 ≠ 0) (testedBody p flag)))) 2 where
  run := by
    intro x y k h
    obtain ⟨j, hj, hc⟩ := testedRepeat iff h
    exact ⟨1 + j, ⟨flag y, (x, flag x), 1, j, ⟨rfl, rfl⟩, hj, rfl⟩, hc⟩

/-- Lift a drift to states with a binary guard field. The generic drift
loop then compiles each body followed by the next test. An expansion
accounts for the extra abstract action without altering the source run. -/
def loopByDrift {p : Kernel A A} {g : A → Prop} {flag : A → Nat}
    (test : Pass (Kernel.act (fun x => (x, flag x))) limit)
    (iff : ∀ x, flag x ≠ 0 ↔ g x) (binary : ∀ x, flag x ≤ 1)
    (c : Pass p limit) (d : Drift p) : Pass (Kernel.loop g p) limit :=
  let body := (fromFlag c).thenDo test
  let run := Pass.loopDrift flagGuard body (testedDrift d binary)
  (finishFlag (test.thenDo run)).expand (testedExpansion iff)

/-- Lift a live-value invariant across the binary guard field. The initial
flag fits by the input representation; later flags fit the initial cap
because they are binary. -/
private def testedBound {p : Kernel A A} {flag : A → Nat}
    (bound : IterationBound p) (binary : ∀ x, flag x ≤ 1) : IterationBound (testedBody p flag) where
  cap := bound.cap
  inv m k x := bound.inv m k x.1 ∧ (1 < m → x.2 < m)
  start h := ⟨bound.start (sizeBeforeFlag h), fun _ =>
    h.fits _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
  step := by
    intro m k x y j hinv hrun
    obtain ⟨z, i, l, hp, hflag, rfl⟩ := hrun
    obtain ⟨rfl, rfl⟩ := hflag
    exact ⟨bound.step hinv.1 hp, fun hm => (binary z).trans_lt hm⟩
  fits hm h := sizeWithFlag (bound.fits hm h.1) ((h.2 hm).trans_le (bound.cap.covers _ _))

/-- Compile a statement-tested loop using a bound on live values indexed
by the number of completed iterations. The binary guard adds no live growth. -/
def loopByBound {p : Kernel A A} {g : A → Prop} {flag : A → Nat}
    (test : Pass (Kernel.act (fun x => (x, flag x))) limit)
    (iff : ∀ x, flag x ≠ 0 ↔ g x) (binary : ∀ x, flag x ≤ 1)
    (c : Pass p limit) (bound : IterationBound p) : Pass (Kernel.loop g p) limit :=
  let body := (fromFlag c).thenDo test
  let run := Pass.loopBound flagGuard body (testedBound bound binary)
  (finishFlag (test.thenDo run)).expand (testedExpansion iff)

/-- Lift a work-indexed live-value invariant to the binary-flagged
body. The extra flag action can only increase the consumed work. -/
private def testedCostInvariant {p : Kernel A A} {flag : A → Nat}
    (bound : CostInvariant p) (binary : ∀ x, flag x ≤ 1) :
    CostInvariant (testedBody p flag) where
  cap := bound.cap
  inv m k x := bound.inv m k x.1 ∧ (1 < m → x.2 < m)
  start h := ⟨bound.start (sizeBeforeFlag h), fun _ =>
    h.fits _ (List.mem_append_right _ (List.mem_singleton_self _))⟩
  step := by
    intro m k x y j n hinv hrun hn
    obtain ⟨z, i, l, hp, hflag, rfl⟩ := hrun
    obtain ⟨rfl, rfl⟩ := hflag
    exact ⟨bound.step hinv.1 hp (by omega), fun hm => (binary z).trans_lt hm⟩
  fits hm h := sizeWithFlag (bound.fits hm h.1) ((h.2 hm).trans_le (bound.cap.covers _ _))

/-- Compile a statement-tested loop with a live-value invariant
indexed by consumed work. -/
def loopByCostInvariant {p : Kernel A A} {g : A → Prop} {flag : A → Nat}
    (test : Pass (Kernel.act (fun x => (x, flag x))) limit)
    (iff : ∀ x, flag x ≠ 0 ↔ g x) (binary : ∀ x, flag x ≤ 1)
    (c : Pass p limit) (bound : CostInvariant p) : Pass (Kernel.loop g p) limit :=
  let body := (fromFlag c).thenDo test
  let run := Pass.loopCostInvariant flagGuard body (testedCostInvariant bound binary)
  (finishFlag (test.thenDo run)).expand (testedExpansion iff)

/-- A linear body rate supplies a drift even if the test itself needs a
nonlinear temporary envelope. -/
def loopByRate {p : Kernel A A} {g : A → Prop} {flag : A → Nat}
    (test : Pass (Kernel.act (fun x => (x, flag x))) limit)
    (iff : ∀ x, flag x ≠ 0 ↔ g x) (binary : ∀ x, flag x ≤ 1)
    (c : Pass p limit) {d : Nat} (rate : c.range.Rate d) :
    Pass (Kernel.loop g p) limit :=
  loopByDrift test iff binary c (Drift.ofRate c rate)

end Pass

end MachineKit.Control
