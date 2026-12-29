import BlockFlow.Ipm.Nonlinear.Words.Runtime.FinalCheck
import BlockFlow.Ipm.Nonlinear.Words.Runtime.Valid

/-! # Capped trials with a Boolean residual test

Every attempted tape starts at the same reset image. The attempt
returns a checked buffer or fails. Widths, thresholds and fuel are
integer inputs to the program. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} {t : Trial S D K}

open Engine.Independent Engine.Stochastic BlockFlow.Gen BlockFlow.Algo
variable {a : Layout} {q : Precision t} {extra : Mutable → Prop} {f : Handlers}

def Handlers.attempt (f : Handlers) (a : Layout) (p q : ℕ) (x : Reset.Input)
    (fuel : ℕ) (test : Mutable → Bool) (g : Fin K → Draw D) :
    Option {y // test y = true} :=
  (f.packedRun p q (List.ofFn g) a (Reset.reset x) fuel).bind
    (fun y => if h : test y = true then some ⟨y,h⟩ else none)

def Handlers.run (f : Handlers) (a : Layout) (p q : ℕ) (x : Reset.Input)
    (fuel : ℕ) (test : Mutable → Bool) (gs : List (Fin K → Draw D)) :=
  (Process.retry (f.attempt a p q x fuel test)).run gs none

theorem Correct.run_output (hf : Correct q n a extra f) (ha : Config q n a)
    {x : Reset.Input} (hx : Valid q n a extra (Reset.reset x))
    (test : Mutable → Bool) (gs : List (Fin K → Draw D)) (b : ℕ)
    {y} (hy : f.run a S.p S.q x b test gs = some y) : Valid q n a extra y.val := by
  unfold Handlers.run at hy
  induction gs with
  | nil => contradiction
  | cons g gs ih =>
    rw [Process.retry_run_cons] at hy
    unfold Handlers.attempt at hy
    cases he : f.packedRun S.p S.q (List.ofFn g) a (Reset.reset x) b with
    | none =>
      rw [he] at hy
      exact ih hy
    | some z =>
      rw [he, Option.bind_some] at hy
      split at hy
      · cases hy
        exact hf.run_valid ha hx _ b he
      · exact ih hy

theorem Correct.sound (hf : Correct q n a extra f) (ha : Config q n a)
    {x : Reset.Input} (hx : Valid q n a extra (Reset.reset x))
    {res : FinalCheck.Provider} (hc : FinalCheck.Accurate q n a extra res)
    (gs : List (Fin K → Draw D)) (b : ℕ)
    {y} (hy : f.run a S.p S.q x b (FinalCheck.check a (FinalCheck.threshold t n) res) gs = some y) :
    Passes S t.η (observe S n y.val) := by
  have hv := hf.run_output ha hx _ gs b hy
  exact FinalCheck.sound hc ha.positive hv.1 hv.2 y.property

variable [NeZero D]

theorem Correct.almost (hf : Correct q n a extra f) (ha : Config q n a)
    {x : Reset.Input} (hx : Retained q n a extra (Reset.reset x))
    (hzero : observe S n (Reset.reset x) = (0,0))
    {res : FinalCheck.Provider} (hc : FinalCheck.Accurate q n a extra res)
    (retries : ℕ) :
    Almost ((tapePMF (Law.uniform (Fin K → Draw D)) (2*retries)).map
      (f.run a S.p S.q x (Cap.limit K (2/t.k))
        (FinalCheck.check a (FinalCheck.threshold t n) res)))
      (fun o => o ≠ none) (ENNReal.ofReal ((1/4 : ℝ)^retries)) := by
  let test := FinalCheck.check a (FinalCheck.threshold t n) res
  have h := hf.retry_test (fun y => test y = true) ha hx hzero
    (fun _ hy hl => FinalCheck.accepts hc ha.positive hy hl) retries
  have he : (f.attempt a S.p S.q x (Cap.limit K (2/t.k)) test : (Fin K → Draw D) → _) =
      Cap.attempt (f.process a S.p S.q D) (a.fee S.p S.q)
        (Reset.reset x) (fun y => test y = true) (2/t.k) K := by
    funext g
    unfold Handlers.attempt Cap.attempt
    rw [Handlers.packedRun_eq]
    congr 1
    funext y
    split <;> simp_all only
  unfold Handlers.run
  change Almost ((tapePMF _ _).map (fun gs =>
    (Process.retry (f.attempt a S.p S.q x (Cap.limit K (2/t.k)) test)).run gs none)) _ _
  rw [he]
  exact h

end BlockFlow.Ipm.Nonlinear.Words.Runtime
