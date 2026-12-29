import BlockFlow.Impl.Finite.RationalServiceTrace
import BlockFlow.Impl.Level.RationalTraceErasure

/-!
# Word-service calls on mixed scalar/sign computations

A checked hierarchy trace invokes one common compiled word program
for every exact rational question. Sign tapes are external random
answers. The measured sign interpreter's count covers the total
machine work of its actual rational calls, including paths whose
randomized graph quality fails.
-/

namespace BlockFlow.Impl.Finite.RationalService

open BlockFlow.Spec Engine Engine.RationalWords
open Formalgo MachineKit.Portable
open BlockFlow.Impl

variable {PC A : Type} [Fintype PC]

/-- Actual mixed computation with machine certificates for every
numerical request, and the received tapes on every sign branch. -/
inductive MixedCalls (p : Program PC) (w : ℕ) :
    Method (Level.Ret ℚ) A → A → ℕ → ℕ → Prop
  | done (a : A) : MixedCalls p w (.done a) a 0 0
  | scalar {q : OpQ ℚ} {k : OpRet ℚ q → Method (Level.Ret ℚ) A}
      {x : OpRet ℚ q} {a : A} {count t u : ℕ}
      (hx : replyRat q = some x)
      (hout : Outputs p (tdWordRAM wordArithmetic) (query q) (replyCode q x))
      (hsize : p.wordSize (query q) ≤ p.width + p.scale * (w+4))
      (ht : HaltsWithin p (tdWordRAM wordArithmetic) (query q) t)
      (rest : MixedCalls p w (k x) a count u) :
      MixedCalls p w (.call (.scalar q) k) a (opFee 1 q+count) (t+u)
  | signs {n T : ℕ} {k : Level.Ret ℚ (.signs n T) → Method (Level.Ret ℚ) A}
      {a : A} {count t : ℕ} (tape : Level.SignRet ⟨n,T⟩)
      (rest : MixedCalls p w (k tape) a count t) :
      MixedCalls p w (.call (.signs n T) k) a (n*T+count) t

-- Sketch: Every checked scalar query invokes the same compiled
-- program, with operand width at most w. Sign replies are carried
-- into the corresponding continuation without additional scalar
-- machine work. The mixed execution and measured count agree.
private theorem mixed_charge (p : Program PC) (C w : ℕ)
    (hs : ∀ {w : ℕ} {q : OpQ ℚ}, OpWidth w q → Realizes p C w q)
    (m : Method (Level.Ret ℚ) A) (hw : Level.WidthTrace w m) :
    (Level.rationalSignsMeasured m).Ensures (fun out =>
      ∃ a count t, out = some (a,count) ∧ MixedCalls p w m a count t ∧
        t ≤ count * (C*(24*w+77))) := by
  induction m with
  | done a => exact ⟨a,0,0,rfl,.done a,by simp⟩
  | call q k ih =>
    cases q with
    | scalar q =>
      obtain ⟨hq,x,hx,hrest⟩ := hw
      obtain ⟨hout,hsz,t,hcost,ht⟩ := hs hq
      simp only [Level.rationalSignsMeasured,hx,Method.ensures_bind]
      refine (ih x hrest).weaken ?_
      intro out hout'
      obtain ⟨a,count,u,rfl,hu,hb⟩ := hout'
      apply (Method.ensures_pure _ _).mpr
      refine ⟨a,opFee 1 q+count,t+u,rfl,.scalar hx (hout x hx) hsz ht hu,?_⟩
      have hq1 : opFee 1 q = 1 := by cases q <;> rfl
      rw [hq1,Nat.add_mul,Nat.one_mul]
      omega
    | signs n T =>
      simp only [Level.rationalSignsMeasured,Method.ensures_bind,Method.ensures_ask]
      intro tape
      refine (ih tape (hw tape)).weaken ?_
      intro out hout
      obtain ⟨a,count,t,rfl,ht,hb⟩ := hout
      apply (Method.ensures_pure _ _).mpr
      refine ⟨a,n*T+count,t,rfl,.signs tape ht,?_⟩
      exact hb.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

-- Sketch: Choose the common program once, before fixing the
-- hierarchy, public operand width, or particular random replies.
-- Apply the mixed-call induction at that program.
theorem mixed_word_trace :
    ∃ (C : ℕ) (PC : Type) (_ : Fintype PC) (p : Program PC),
      ∀ {A : Type} (m : Method (Level.Ret ℚ) A) (w : ℕ),
        Level.WidthTrace w m →
        (Level.rationalSignsMeasured m).Ensures (fun out =>
          ∃ a count t, out = some (a,count) ∧ MixedCalls p w m a count t ∧
            t ≤ count*(C*(24*w+77))) := by
  obtain ⟨C,PC,inst,p,hs⟩ := word_service
  exact ⟨C,PC,inst,p,fun m w hm => mixed_charge p C w hs m hm⟩

end BlockFlow.Impl.Finite.RationalService
