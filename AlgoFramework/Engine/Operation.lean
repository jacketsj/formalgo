import Engine.Component
import Engine.Fold

/-! Verify a deterministic state update against a public protocol. A
representation proof about just one step can be reused in every deployment
of that update, including a family of independent copies. -/
namespace Engine.Protocol
variable {I J O S T M N : Type}

/-- One deterministic update, with the state first on both sides. -/
def action (start : S) (f : S × I → S × O) : Protocol I O S where
  initial := start
  step i s o t := (t, o) = f (s, i)

variable {start : S} {f : S × I → S × O} {spec : Protocol I O M}

/-- Prove the meaning of an update with a representation invariant. -/
theorem represents (rel : S → M → Prop) (initial : rel start spec.initial)
    (move : ∀ s m i, rel s m → ∃ n, spec.step i m (f (s, i)).2 n ∧ rel (f (s, i)).1 n) :
    (action start f).Refines spec := by
  refine ⟨rel, initial, ?_⟩
  intro i s m o t hr h
  obtain ⟨n, hs, hn⟩ := move s m i hr
  change (t, o) = f (s, i) at h
  rw [← h] at hs hn
  exact ⟨n, hs, hn⟩

/-- A history-based specification only needs the empty summary and one
update equation. The stored state can omit the history entirely. -/
theorem summarizes {answer : List I → O → Prop} (summary : List I → S)
    (empty : start = summary [])
    (step : ∀ xs i, (f (summary xs, i)).1 = summary (i :: xs) ∧
      answer (i :: xs) (f (summary xs, i)).2) :
    (action start f).Refines (.history answer) :=
  represents (fun s m => s = summary m) empty (by
    rintro _ m i rfl
    exact ⟨i :: m, ⟨(step m i).2, rfl⟩, (step m i).1⟩)

namespace Refines

/-- Use a public operation proof with a pure stateful traversal. This
also covers initial states computed from the input rather than fixed in
the program. The scan may be one part of a larger mathematical function. -/
theorem scan (h : (action start f).Refines spec) (xs : List I) :
    spec.accepts xs (Kernel.scanResult (fun s i => f (s, i)) xs start).1 := by
  apply h.accepts
  suffices ∀ s, (action start f).Trace s xs
      (Kernel.scanResult (fun t i => f (t, i)) xs s).1 from this start
  induction xs with
  | nil => exact fun s => .nil _
  | cons i xs ih =>
    intro s
    exact .cons (show (action start f).step i s (f (s,i)).2 (f (s,i)).1 from Prod.eta _)
      (ih _)

/-- Extract a local service proof for any context in which the operation
is run. The representation is chosen once, before the first request. -/
theorem operation (h : (action start f).Refines spec) :
    ∃ rel, rel start spec.initial ∧
      (Kernel.act f).Serves spec rel (fun _ => 0) (fun _ => 1) := by
  obtain ⟨rel, hi, move⟩ := h
  refine ⟨rel, hi, Kernel.Serves.of_action f ?_⟩
  intro i s m hsm
  exact move i s m _ _ hsm (Prod.eta _)

/-- Deploy the operation on an entire stream and forget its final
private state. -/
theorem stream (h : (action start f).Refines spec) :
    ((Kernel.act f).serve start).Solves spec.accepts (fun xs => (1 + 1) * xs.length + 0 + 3) := by
  obtain ⟨_, hi, one⟩ := h.operation
  exact one.serve hi

/-- The delayed second action sees the reply to the first one. Its
public guarantee only depends on the first protocol, and hence is
stable under an implementation change. -/
theorem actions {g : T × O → T × J} {init : T} {target : Protocol O J N}
    (h : (action start f).Refines spec) (j : (action init g).Refines target) :
    (action (start, init) (fun x =>
      let a := f (x.1.1, x.2)
      let b := g (x.1.2, a.2)
      ((a.1, b.1), b.2))).Refines (spec.pipe target) := by
  obtain ⟨r, hr, left⟩ := h
  obtain ⟨s, hs, right⟩ := j
  refine represents (fun x m => r x.1 m.1 ∧ s x.2 m.2) ⟨hr, hs⟩ ?_
  rintro ⟨a, b⟩ ⟨m, n⟩ i ⟨ha, hb⟩
  obtain ⟨u, hu, hu'⟩ := left i a m _ _ ha (Prod.eta _)
  obtain ⟨v, hv, hv'⟩ := right (f (a, i)).2 b n _ _ hb (Prod.eta _)
  exact ⟨(u, v), ⟨_, hu, hv⟩, hu', hv'⟩

end Refines
end Engine.Protocol
