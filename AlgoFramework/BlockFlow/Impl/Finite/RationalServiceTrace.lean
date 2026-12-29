import BlockFlow.Impl.Finite.RationalServiceBound

/-!
# Charging a bounded rational trace to the compiled service

This theorem accounts for the actual word-machine invocations.
Continuation control and data transfer between calls are separate.
-/

namespace BlockFlow.Impl.Finite.RationalService

open BlockFlow.Spec Engine Engine.RationalWords
open Formalgo MachineKit.Portable

variable {PC A : Type} [Fintype PC]

/-- Record an actual invocation with its time, width and reply,
then continue on precisely the reply it produced. -/
inductive Calls (p : Program PC) (w : ℕ) : Method (OpRet ℚ) A → A → ℕ → Prop
  | done (a : A) : Calls p w (.done a) a 0
  | call {q : OpQ ℚ} {k : OpRet ℚ q → Method (OpRet ℚ) A}
      {x : OpRet ℚ q} {t u : ℕ} {a : A}
      (hx : replyRat q = some x)
      (hout : Outputs p (tdWordRAM wordArithmetic) (query q) (replyCode q x))
      (hsize : p.wordSize (query q) ≤ p.width + p.scale * (w+4))
      (ht : HaltsWithin p (tdWordRAM wordArithmetic) (query q) t)
      (rest : Calls p w (k x) a u) : Calls p w (.call q k) a (t+u)

-- Sketch: Debit a unit for each supported request. A call at
-- zero budget is impossible because every reply type is inhabited.
private theorem charge (p : Program PC) (C : ℕ)
    (hs : ∀ {w : ℕ} {q : OpQ ℚ}, OpWidth w q → Realizes p C w q)
    {m : Method (OpRet ℚ) A} {w n fee : ℕ}
    (hw : RatWidthTrace w m) (hn : m.Within (opFee fee) n) :
    ∃ a t, evalRat m = some a ∧ Calls p w m a t ∧ t ≤ n * (C * (24*w+77)) := by
  induction m generalizing n with
  | done a => exact ⟨a, 0, rfl, .done a, Nat.zero_le _⟩
  | call q k ih =>
    obtain ⟨hq,x,hx,hrest⟩ := hw
    have h1 : opFee fee q = 1 := by
      cases q <;> first | rfl | exact False.elim hq
    obtain ⟨hout,hsz,t,hcost,ht⟩ := hs hq
    cases n with
    | zero =>
      have hne : ∀ q, Nonempty (OpRet ℚ q) := by
        intro j
        cases j <;> simp only [OpRet] <;> infer_instance
      obtain ⟨_,u,hu⟩ := Method.Accounts.exists_result hne (hn x)
      change opFee fee q + u ≤ 0 at hu
      omega
    | succ n =>
      have hk : (k x).Within (opFee fee) n :=
        Method.Accounts.weaken (hn x) fun _ u hu => by
          change opFee fee q + u ≤ n + 1 at hu
          omega
      obtain ⟨a,u,ha,hu,hb⟩ := ih x hrest hk
      refine ⟨a,t+u,?_,.call hx (hout x hx) hsz ht hu,?_⟩
      · rw [evalRat, Method.interpret, hx]
        exact ha
      · rw [Nat.succ_mul]
        omega

-- Sketch: Choose the service once, before fixing the result
-- type, caller, operand envelope or request allowance.
theorem word_trace :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (p : Program PC),
      ∀ {A : Type} {m : Method (OpRet ℚ) A} {w n fee : ℕ},
        RatWidthTrace w m → m.Within (opFee fee) n →
        ∃ a t, evalRat m = some a ∧ Calls p w m a t ∧ t ≤ n * (C * (24*w+77)) := by
  obtain ⟨C, PC, inst, p, hs⟩ := word_service
  exact ⟨C, PC, inst, p, fun {_ _ _ _ _} hw hn => charge p C hs hw hn⟩

end BlockFlow.Impl.Finite.RationalService
