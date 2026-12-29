import Mathlib.Data.List.Basic

/-!
# Deterministic client programs and local proof rules

LLM-generated; not checked by a human.

`work` counts the resources specified by the client. A target theorem separately
justifies each charge. A value packaged with zero work is free only in this model.
-/

namespace CompilerLab

structure Job (α : Type) where
  result : α
  work : ℕ
  deriving Repr

namespace Job

variable {α β S I O A : Type}

/-- Require a postcondition and a resource budget on the same execution. -/
def Meets (j : Job α) (P : α → Prop) (budget : ℕ) : Prop :=
  P j.result ∧ j.work ≤ budget

def thenDo (a : Job α) (k : α → Job β) : Job β :=
  let b := k a.result
  ⟨b.result, a.work + b.work⟩

theorem seq {a : Job α} {k : α → Job β} {P : α → Prop} {Q : β → Prop} {n m : ℕ}
    (ha : a.Meets P n) (hb : ∀ x, P x → (k x).Meets Q m) :
    (a.thenDo k).Meets Q (n + m) :=
  ⟨(hb _ ha.1).1, Nat.add_le_add ha.2 (hb _ ha.1).2⟩

def iterate (step : S → Job S) : ℕ → S → Job S
  | 0, s => ⟨s, 0⟩
  | n+1, s => (step s).thenDo (iterate step n)

/-- Track a step-indexed invariant. Pay for the executed operations in `step`. -/
theorem iterate_spec (step : S → Job S) (P : ℕ → S → Prop) (bound n : ℕ)
    (next : ∀ i < n, ∀ s, P i s → (step s).Meets (P (i+1)) bound)
    (s : S) (hs : P 0 s) : (iterate step n s).Meets (P n) (n * bound) := by
  induction n generalizing P s with
  | zero => exact ⟨hs, Nat.zero_le _⟩
  | succ n ih =>
    rw [iterate, Nat.succ_mul, Nat.add_comm (n * bound)]
    apply seq (next 0 (by omega) s hs)
    intro t ht
    exact ih (fun i => P (i+1)) (fun i hi => next (i+1) (by omega)) t ht

/-- The test is charged once per visit, including the last. Fuel prevents silent divergence. -/
def loop (active : S → Bool) (step : S → Job S) : ℕ → S → Job S
  | 0, s => ⟨s, 1⟩
  | n+1, s =>
    if active s then
      let rest := (step s).thenDo (loop active step n)
      ⟨rest.result, 1 + rest.work⟩
    else ⟨s, 1⟩

/-- Rank and remaining work are separate. Only the current step needs a proof. -/
theorem loop_spec (active : S → Bool) (step : S → Job S)
    (P : S → Prop) (rank credit : S → ℕ)
    (next : ∀ s, P s → active s = true →
      P (step s).result ∧ rank (step s).result < rank s ∧
        1 + (step s).work + credit (step s).result ≤ credit s)
    (fuel : ℕ) (s : S) (hs : P s) (hf : rank s ≤ fuel) :
    (loop active step fuel s).Meets (fun t => P t ∧ active t = false) (credit s + 1) := by
  induction fuel generalizing s with
  | zero =>
    have h : active s = false := by
      cases he : active s
      · rfl
      · have := (next s hs he).2.1; omega
    exact ⟨⟨hs,h⟩, by simp [loop]⟩
  | succ n ih =>
    rw [loop]
    split
    · rename_i h
      obtain ⟨hp, hr, hc⟩ := next s hs h
      obtain ⟨hout, hw⟩ := ih _ hp (by omega)
      exact ⟨hout, by dsimp only [thenDo]; omega⟩
    · rename_i h
      exact ⟨⟨hs, by simpa using h⟩, by simp⟩

/-- Reusable operation interface. State is threaded explicitly. -/
abbrev Method (S I O : Type) := S → I → Job (O × S)

def batch (op : Method S I O) : S → List I → Job (List O × S)
  | s, [] => ⟨([],s), 0⟩
  | s, i :: is =>
    let a := op s i
    let b := batch op a.result.2 is
    ⟨(a.result.1 :: b.result.1, b.result.2), a.work + b.work⟩

/-- An implementation can change representation and prices while preserving the behavior. -/
structure Refines (impl : Method S I O) (model : Method A I O)
    (rep : S → A → Prop) (potential : S → ℕ) : Prop where
  localStep : ∀ s a, rep s a → ∀ i,
    (impl s i).result.1 = (model a i).result.1 ∧
    rep (impl s i).result.2 (model a i).result.2 ∧
    (impl s i).work + potential (impl s i).result.2 ≤ (model a i).work + potential s

theorem Refines.batch_spec {impl : Method S I O} {model : Method A I O}
    {rep : S → A → Prop} {potential : S → ℕ} (h : Refines impl model rep potential)
    {s : S} {a : A} (hs : rep s a) (is : List I) :
    (batch impl s is).result.1 = (batch model a is).result.1 ∧
    rep (batch impl s is).result.2 (batch model a is).result.2 ∧
    (batch impl s is).work + potential (batch impl s is).result.2 ≤
      (batch model a is).work + potential s := by
  induction is generalizing s a with
  | nil => exact ⟨rfl, hs, Nat.le_refl _⟩
  | cons i is ih =>
    obtain ⟨ho, hr, hc⟩ := h.localStep s a hs i
    obtain ⟨hos, hrs, hcs⟩ := ih hr
    simp only [batch]
    exact ⟨congrArg₂ List.cons ho hos, hrs, by omega⟩

end Job
end CompilerLab
