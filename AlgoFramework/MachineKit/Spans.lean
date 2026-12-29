import MachineKit.Control

/-! Contiguous register representations and their bounded-cost IR implementations. -/
namespace MachineKit.Control
open Formalgo.Lib.IR

/-- Store a list of words in consecutive variables starting at `base`. -/
def Span (base : Nat) (xs : List Nat) (env : Env) : Prop :=
  ∀ i (h : i < xs.length), env (base + i) = xs[i]

namespace Span
variable {base : Nat} {xs ys : List Nat} {env : Env}

theorem append : Span base (xs ++ ys) env ↔
    Span base xs env ∧ Span (base + xs.length) ys env := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hi' : i < (xs ++ ys).length := by simp; omega
      calc
        env (base + i) = (xs ++ ys)[i] := h i hi'
        _ = xs[i] := List.getElem_append_left hi
    · intro i hi
      have he := h (xs.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega : xs.length ≤ xs.length + i)] at he
      simpa [Nat.add_assoc] using he
  · rintro ⟨hx, hy⟩ i hi
    by_cases hl : i < xs.length
    · rw [List.getElem_append_left hl]
      exact hx i hl
    · have hr : i - xs.length < ys.length := by simp at hi; omega
      have he := hy (i - xs.length) hr
      rw [List.getElem_append_right (by omega : xs.length ≤ i)]
      rwa [show base + xs.length + (i - xs.length) = base + i by omega] at he

theorem singleton {x : Nat} : Span base [x] env ↔ env base = x := by
  constructor
  · intro h
    simpa using h 0 (by simp)
  · intro h i hi
    have : i = 0 := by simpa using hi
    subst i
    simpa using h

theorem cons {x : Nat} : Span base (x :: xs) env ↔
    env base = x ∧ Span (base + 1) xs env := by
  exact (append (xs := [x]) (ys := xs)).trans (and_congr singleton Iff.rfl)

end Span

/-- Read `width` words into a consecutive span. -/
def readSpan (base : Nat) : Nat → Stmt
  | 0 => .skip
  | n + 1 => .seq (.readIn base) (readSpan (base + 1) n)

/-- Write the contents of a consecutive span. -/
def writeSpan (base : Nat) : Nat → Stmt
  | 0 => .skip
  | n + 1 => .seq (.writeOut (.var base)) (writeSpan (base + 1) n)

/-- Assign successive registers from a list of expressions. -/
def moveSpan (dst : Nat) : List Expr → Stmt
  | [] => .skip
  | e :: es => .seq (.setVar dst e) (moveSpan (dst + 1) es)

def refs (base : Nat) : Nat → List Expr
  | 0 => []
  | n + 1 => .var base :: refs (base + 1) n

/-- Copy a register span. The soundness lemma uses disjoint source and destination spans. -/
def copySpan (dst src width : Nat) : Stmt := moveSpan dst (refs src width)

@[simp] theorem readSpan_wf (base width : Nat) : (readSpan base width).wfCalls [] := by
  induction width generalizing base <;> simp [readSpan, Stmt.wfCalls, *]

@[simp] theorem writeSpan_wf (base width : Nat) : (writeSpan base width).wfCalls [] := by
  induction width generalizing base <;> simp [writeSpan, Stmt.wfCalls, *]

@[simp] theorem moveSpan_wf (dst : Nat) (es : List Expr) : (moveSpan dst es).wfCalls [] := by
  induction es generalizing dst <;> simp [moveSpan, Stmt.wfCalls, *]

@[simp] theorem copySpan_wf (dst src width : Nat) : (copySpan dst src width).wfCalls [] :=
  moveSpan_wf _ _

@[simp] theorem refs_length (base width : Nat) : (refs base width).length = width := by
  induction width generalizing base <;> simp [refs, *]

theorem refs_mem {base width : Nat} {e : Expr} (h : e ∈ refs base width) :
    ∃ i, base ≤ i ∧ i < base + width ∧ e = .var i := by
  induction width generalizing base with
  | zero => simp [refs] at h
  | succ n ih =>
    simp only [refs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨base, le_rfl, by omega, rfl⟩
    · obtain ⟨i, hi, hj, rfl⟩ := ih h
      exact ⟨i, by omega, by omega, rfl⟩

theorem refs_maxVar (base width : Nat) : ∀ e ∈ refs base width, e.maxVar ≤ base + width := by
  intro e h
  obtain ⟨i, _, hi, rfl⟩ := refs_mem h
  simp only [Expr.maxVar]
  omega

theorem refs_eval {base W : Nat} {xs : List Nat} {env : Env}
    (hspan : Span base xs env) (hcap : ∀ n ∈ xs, n < W) :
    evalExprs W env (refs base xs.length) = some xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := Span.cons.mp hspan
    have hv := hcap x (List.mem_cons_self)
    have ht := ih hs (fun n hn => hcap n (List.mem_cons_of_mem _ hn))
    simp [refs, evalExprs, evalExpr, hx, hv, ht]

private theorem extendSpan {base x : Nat} {xs : List Nat} {env env' : Env}
    (hs : Span (base + 1) xs env')
    (frame : ∀ i, i < base + 1 ∨ base + 1 + xs.length ≤ i → env' i = (env.set base x) i) :
    Span base (x :: xs) env' ∧
      (∀ i, i < base ∨ base + (x :: xs).length ≤ i → env' i = env i) := by
  refine ⟨Span.cons.mpr ⟨?_, hs⟩, ?_⟩
  · rw [frame base (Or.inl (by omega)), Env.set_self]
  · intro i hi
    simp only [List.length_cons] at hi
    rw [frame i (by omega), Env.set_ne _ _ (by omega)]

theorem readSpan_run {W base : Nat} {st : State} {xs rest : List Nat}
    (hin : st.inStream = xs ++ rest) (hcap : ∀ n ∈ xs, n < W) :
    ∃ st', Exec [] W (readSpan base xs.length) st st' (xs.length + 1) ∧
      Span base xs st'.env ∧ st'.inStream = rest ∧ st'.heap = st.heap ∧
      st'.outStream = st.outStream ∧
      (∀ i, i < base ∨ base + xs.length ≤ i → st'.env i = st.env i) := by
  induction xs generalizing base st with
  | nil => exact ⟨st, Exec.skip st, by simp [Span], hin, rfl, rfl, fun _ _ => rfl⟩
  | cons x xs ih =>
    let mid := { st with env := st.env.set base x, inStream := xs ++ rest }
    have hread : Exec [] W (.readIn base) st mid 1 :=
      Exec.readIn st hin (hcap x List.mem_cons_self)
    obtain ⟨last, he, hs, hi, hh, ho, hf⟩ :=
      ih (base := base + 1) (st := mid) rfl (fun n hn => hcap n (List.mem_cons_of_mem _ hn))
    obtain ⟨hspan, hframe⟩ := extendSpan hs hf
    refine ⟨last, ?_, hspan, hi, hh, ho, hframe⟩
    simpa only [List.length_cons, readSpan, Nat.add_comm 1] using Exec.seq hread he

theorem writeSpan_run {W base : Nat} {st : State} {xs : List Nat}
    (hspan : Span base xs st.env) (hcap : ∀ n ∈ xs, n < W) :
    Exec [] W (writeSpan base xs.length) st { st with outStream := st.outStream ++ xs }
      (xs.length + 1) := by
  induction xs generalizing base st with
  | nil => simpa [writeSpan] using Exec.skip (procs := []) (W := W) st
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := Span.cons.mp hspan
    let mid := { st with outStream := st.outStream ++ [x] }
    have hwrite : Exec [] W (.writeOut (.var base)) st mid 1 :=
      Exec.writeOut st (by simp [evalExpr, hx, hcap x List.mem_cons_self])
    have htail := ih (base := base + 1) (st := mid) hs
      (fun n hn => hcap n (List.mem_cons_of_mem _ hn))
    simpa only [List.length_cons, writeSpan, Nat.add_comm 1, mid, List.append_assoc,
      List.singleton_append] using Exec.seq hwrite htail

private theorem evalExpr_set_below {W dst v : Nat} {e : Expr} {env : Env}
    (h : e.maxVar ≤ dst) : evalExpr W (env.set dst v) e = evalExpr W env e := by
  induction e with
  | lit n => rfl
  | var i =>
    simp only [Expr.maxVar] at h
    have hne : i ≠ dst := by intro he; subst i; omega
    simp [evalExpr, Env.set_ne _ _ hne]
  | bin op e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.maxVar, max_le_iff] at h
    simp only [evalExpr, ih₁ h.1, ih₂ h.2]

private theorem evalExprs_set {W dst v : Nat} {es : List Expr} {env : Env}
    (stable : ∀ e ∈ es, evalExpr W (env.set dst v) e = evalExpr W env e) :
    evalExprs W (env.set dst v) es = evalExprs W env es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [evalExprs, stable e List.mem_cons_self,
      ih (fun e he => stable e (List.mem_cons_of_mem _ he))]

/-- Assignment is sound when writes to the destination cannot change the expressions. -/
private theorem transfer_run {W dst : Nat} {st : State} {es : List Expr} {xs : List Nat}
    (he : evalExprs W st.env es = some xs)
    (stable : ∀ e ∈ es, ∀ i, dst ≤ i → i < dst + es.length → ∀ env v,
      evalExpr W (env.set i v) e = evalExpr W env e) :
    ∃ st', Exec [] W (moveSpan dst es) st st' (es.length + 1) ∧
      Span dst xs st'.env ∧ st'.inStream = st.inStream ∧ st'.heap = st.heap ∧
      st'.outStream = st.outStream ∧
      (∀ i, i < dst ∨ dst + xs.length ≤ i → st'.env i = st.env i) := by
  induction es generalizing dst xs st with
  | nil =>
    simp only [evalExprs, Option.some.injEq] at he
    subst xs
    exact ⟨st, Exec.skip st, by simp [Span], rfl, rfl, rfl, fun _ _ => rfl⟩
  | cons e es ih =>
    simp only [evalExprs, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at he
    obtain ⟨x, hx, ys, hy, rfl⟩ := he
    let mid := { st with env := st.env.set dst x }
    have hset : Exec [] W (.setVar dst e) st mid 1 := Exec.setVar st hx
    have htail : evalExprs W mid.env es = some ys := by
      rw [show mid.env = st.env.set dst x from rfl, evalExprs_set]
      · exact hy
      · intro e hmem
        exact stable e (List.mem_cons_of_mem _ hmem) dst le_rfl (by simp) _ _
    obtain ⟨last, hr, hs, hi, hh, ho, hf⟩ := ih (dst := dst + 1) (st := mid) htail (by
      intro e hmem i hil hir env v
      exact stable e (List.mem_cons_of_mem _ hmem) i (by omega) (by simp; omega) env v)
    obtain ⟨hspan, hframe⟩ := extendSpan hs hf
    refine ⟨last, ?_, hspan, hi, hh, ho, hframe⟩
    simpa only [List.length_cons, moveSpan, Nat.add_comm 1] using Exec.seq hset hr

/-- Evaluate expressions in the original registers and move their results to scratch. -/
theorem moveSpan_run {W dst : Nat} {st : State} {es : List Expr} {xs : List Nat}
    (he : evalExprs W st.env es = some xs) (hmax : ∀ e ∈ es, e.maxVar ≤ dst) :
    ∃ st', Exec [] W (moveSpan dst es) st st' (es.length + 1) ∧
      Span dst xs st'.env ∧ st'.inStream = st.inStream ∧ st'.heap = st.heap ∧
      st'.outStream = st.outStream ∧
      (∀ i, i < dst ∨ dst + xs.length ≤ i → st'.env i = st.env i) :=
  transfer_run he (fun e h _ hi _ _ _ => evalExpr_set_below ((hmax e h).trans hi))

/-- Copy from a higher, disjoint source span to a lower destination span. -/
theorem copySpan_run {W dst src : Nat} {st : State} {xs : List Nat}
    (hdisj : dst + xs.length ≤ src) (hspan : Span src xs st.env)
    (hcap : ∀ n ∈ xs, n < W) :
    ∃ st', Exec [] W (copySpan dst src xs.length) st st' (xs.length + 1) ∧
      Span dst xs st'.env ∧ st'.inStream = st.inStream ∧ st'.heap = st.heap ∧
      st'.outStream = st.outStream ∧
      (∀ i, i < dst ∨ dst + xs.length ≤ i → st'.env i = st.env i) := by
  simpa only [copySpan, refs_length] using
    transfer_run (dst := dst) (refs_eval hspan hcap) (by
      intro e hmem i _ hi env v
      obtain ⟨j, hj, _, rfl⟩ := refs_mem hmem
      rw [refs_length] at hi
      simp [evalExpr, Env.set_ne _ _ (by omega : j ≠ i)])

end MachineKit.Control
