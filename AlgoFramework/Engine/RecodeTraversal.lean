import Engine.Recode
import Engine.Fold
import Engine.BatchKernel

/-! Exact representation changes for list traversals. Local actions or service
runs are transported at their original abstract cost; the list encodings
preserve the number of traversed elements. -/
namespace Engine.Kernel

variable {S T A B X Y : Type}

/-- Fold commutes with representations of both its accumulator and items. -/
theorem foldl_recode (state : S → T) (item : A → X) (f : S → A → S) (g : T → X → T)
    (step : ∀ s a, g (state s) (item a) = state (f s a)) (xs : List A) (s : S) :
    (xs.map item).foldl g (state s) = state (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih => simp [step, ih]

/-- The scan transports its emitted elements as well as its accumulator. -/
theorem scanResult_recode (state : S → T) (input : A → X) (output : B → Y)
    (f : S → A → S × B) (g : T → X → T × Y)
    (step : ∀ s a, g (state s) (input a) = (state (f s a).1, output (f s a).2))
    (xs : List A) (s : S) :
    scanResult g (xs.map input) (state s) =
      ((scanResult f xs s).1.map output, state (scanResult f xs s).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih => simp [scanResult, step, ih]

/-- Transform each request-response run of a conversation, preserving every
individual work count and the whole conversation's work. -/
theorem Conversation.recode (state : S → T) (input : A → X) (output : B → Y)
    {p : Kernel (S × A) (S × B)} {q : Kernel (T × X) (T × Y)}
    (call : Recode (fun x => (state x.1, input x.2)) (fun y => (state y.1, output y.2)) p q)
    {s t : S} {xs : List A} {ys : List B} {k : Nat} (run : Conversation p s xs t ys k) :
    Conversation q (state s) (xs.map input) (state t) (ys.map output) k := by
  induction run with
  | nil s => exact .nil (state s)
  | cons move _ ih => exact .cons (call.run move) ih

namespace Recode

/-- Recode a whole fold using just the local transition equation. -/
theorem fold (state : S → T) (item : A → X) (f : S → A → S) (g : T → X → T)
    (step : ∀ s a, g (state s) (item a) = state (f s a)) :
    Recode (fun x => (x.1.map item, state x.2)) (fun y => (y.1.map item, state y.2))
      (Kernel.fold f) (Kernel.fold g) := by
  constructor
  intro x y k h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨Prod.ext rfl (foldl_recode state item f g step x.1 x.2).symm, by simp⟩

/-- Recode a scan with independently encoded source and result elements. -/
theorem scan (state : S → T) (input : A → X) (output : B → Y)
    (f : S → A → S × B) (g : T → X → T × Y)
    (step : ∀ s a, g (state s) (input a) = (state (f s a).1, output (f s a).2)) :
    Recode (fun x => (x.1.map input, state x.2)) (fun y => (y.1.map output, state y.2))
      (Kernel.scan f) (Kernel.scan g) := by
  constructor
  intro x y k h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨(scanResult_recode state input output f g step x.1 x.2).symm, by simp⟩

/-- Recode a batch from a recoding of its arbitrary request-response kernel. -/
theorem batch (state : S → T) (input : A → X) (output : B → Y)
    {p : Kernel (S × A) (S × B)} {q : Kernel (T × X) (T × Y)}
    (call : Recode (fun x => (state x.1, input x.2)) (fun y => (state y.1, output y.2)) p q) :
    Recode (fun x => (x.1.map input, state x.2)) (fun y => (y.1.map output, state y.2))
      p.batch q.batch :=
  ⟨Conversation.recode state input output call⟩

/-- An unchanged input list is kept literally in the view. -/
theorem fold_state (state : S → T) (f : S → A → S) (g : T → A → T)
    (step : ∀ s a, g (state s) a = state (f s a)) :
    Recode (fun x => (x.1, state x.2)) (fun y => (y.1, state y.2))
      (Kernel.fold f) (Kernel.fold g) := by
  simpa only [List.map_id] using fold state id f g step

/-- Only the accumulator changes representation; both lists remain unchanged. -/
theorem scan_state (state : S → T) (f : S → A → S × B) (g : T → A → T × B)
    (step : ∀ s a, g (state s) a = (state (f s a).1, (f s a).2)) :
    Recode (fun x => (x.1, state x.2)) (fun y => (y.1, state y.2))
      (Kernel.scan f) (Kernel.scan g) := by
  simpa only [List.map_id] using scan state id id f g step

/-- A state-only recoding does not map the request or response lists. -/
theorem batch_state (state : S → T) {p : Kernel (S × A) (S × B)}
    {q : Kernel (T × A) (T × B)}
    (call : Recode (fun x => (state x.1, x.2)) (fun y => (state y.1, y.2)) p q) :
    Recode (fun x => (x.1, state x.2)) (fun y => (y.1, state y.2)) p.batch q.batch := by
  simpa only [List.map_id] using batch state id id call

end Recode
end Engine.Kernel
