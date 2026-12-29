import Engine.ScheduleClient
import Engine.Tally

/-! A scheduled computation inherits the resource traces of its chosen
supplier. Caller work, staging and loop tests contribute no supplier
resource charges. -/

namespace Engine.Pool

variable {A I S B : Type}

/-- Secondary charges of the two supplier operations. -/
structure Tally (p : Pool A) (c : Nat) where
  push : Kernel.Tally p.push c
  pop : Kernel.Tally p.pop c

namespace Tally

variable {p : Pool A} {c : Nat} [Inhabited A]

/-- Preserve every supplier operation's trace in a scheduled client.
All other operations have zero secondary charge. -/
def drain (t : Tally p c) (start : I → Charged (S × List A))
    (step : I → S → A → Charged (S × List A)) (finish : S → B) :
    Kernel.Tally (p.drain start step finish) c :=
  let prepareLoad := Kernel.act (fun u : p.State × I × S × List A =>
    ((u.1, u.2.2.2.headD default), u.2.1, u.2.2.1, u.2.2.2.tail))
  let load := (Kernel.Tally.ignore prepareLoad c).thenDo (t.push.first (I × S × List A))
  let reply := Kernel.call (fun u : (p.State × A) × I × S × List A =>
      (u.1.1, u.2.1, (step u.2.1 u.2.2.1 u.1.2).value))
    (fun u => (step u.2.1 u.2.2.1 u.1.2).cost)
  let advance := (t.pop.first (I × S × List A)).thenDo (Kernel.Tally.ignore reply c)
  let body := load.branch advance (fun u => u.2.2.2.length ≠ 0)
  let run := body.loop (fun u => u.2.2.2.length ≠ 0 ∨ p.more u.1)
  let init := Kernel.call (fun i => (p.empty, i, (start i).value)) (fun i => (start i).cost)
  ((Kernel.Tally.ignore init c).thenDo run).thenDo
    (Kernel.Tally.ignore (Kernel.act (fun u : p.State × I × S × List A => finish u.2.2.1)) c)

variable {prefer : A → A → Prop} {rate : Nat → Nat}
  {start : I → Charged (S × List A)} {step : I → S → A → Charged (S × List A)}
  {finish : S → B} {valid : I → Prop} {goal : I → B → Prop} {time : I → Nat}

/-- Specialize an arbitrary scheduled-client contract to a supplier
and retain a trace with the resource bound in terms of actual work. -/
theorem runsFor (t : Tally p c) (supports : p.Supports prefer rate)
    (h : (schedule prefer rate start step finish).RunsFor valid goal time) :
    ∃ K : Nat, ∀ i, valid i → ∃ y k r, (t.drain start step finish).trace i y k r ∧
      goal i y ∧ k ≤ K * (time i + 1) ∧ r ≤ c * k := by
  obtain ⟨K, hk⟩ := (t.drain start step finish).runsFor (h p supports)
  refine ⟨K, fun i hi => ?_⟩
  obtain ⟨y, k, r, trace, hy, work, _⟩ := hk i hi
  exact ⟨y, k, r, trace, hy, work, ((t.drain start step finish).sound trace).2⟩

theorem runsIn (t : Tally p c) (supports : p.Supports prefer rate)
    (h : (schedule prefer rate start step finish).RunsIn goal time) :
    ∃ K : Nat, ∀ i, ∃ y k r, (t.drain start step finish).trace i y k r ∧
      goal i y ∧ k ≤ K * (time i + 1) ∧ r ≤ c * k := by
  obtain ⟨K, hk⟩ := t.runsFor supports (h.assuming (fun _ => True))
  exact ⟨K, fun i => hk i trivial⟩

end Tally
end Engine.Pool
