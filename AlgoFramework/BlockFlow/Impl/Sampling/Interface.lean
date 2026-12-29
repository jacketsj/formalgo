import BlockFlow.Impl.Online.Service
import BlockFlow.Gen.DyadicTape

/-!
# Separate hierarchy, deterministic settings and fair-bit channels

The hierarchy supplies an indexed list of rows. The settings service
sees only four dimensions. The numerical method constructs its own
trial tape from unbiased binary questions. Neither service supplies a
random trial, a numerical iterate or a proof field.
-/

namespace BlockFlow.Impl.Sampling

open Engine BlockFlow.Spec BlockFlow.Impl.Runtime BlockFlow.Impl.Online

/-- Indexed cut rows on the requested split graph. -/
structure Family (v : ℕ) where
  count : ℕ
  rows : Vector (List (Fin v)) count

/-- Input to the deterministic numerical parameter service. -/
structure Shape where
  m : ℕ
  ell : ℕ
  left : ℕ
  count : ℕ

/-- The numerical parameters and counts, independent of all trial outcomes. -/
structure Settings (V : Type) where
  alpha : V
  h : V
  mu : V
  eta : V
  rate : V
  cutoff : V
  bits : ℕ
  up : ℕ
  down : ℕ
  bis : ℕ
  it : ℕ

inductive Ask (V : Type) where
  | op (q : OpQ V)
  | cuts (r : Request V)
  | settings (s : Shape)
  | bit

/-- A bit request always returns one binary digit. -/
def Answer (V : Type) : Ask V → Type
  | .op q => OpRet V q
  | .cuts r => Option (Family (r.n + r.m))
  | .settings _ => Settings V
  | .bit => Fin 2

variable {V : Type}

/-- Unit cost for each bit and separate charges for the two other services. -/
def fee (hCost c u : ℕ) : Ask V → ℕ
  | .op q => opFee hCost q
  | .cuts _ => c
  | .settings _ => u
  | .bit => 1

/-- Required randomness in binary digits. -/
def Settings.cost (d : Settings V) (t : ℕ) := t * (d.it * (d.bits + d.bits))

/-- Attach a fresh table of paired draws for each trial. -/
def assemble {v : ℕ} (f : Family v) (d : Settings V)
    (gs : List (Fin d.it → Fin (2 ^ d.bits) × Fin (2 ^ d.bits))) : Ticket V :=
  ⟨v, f.count, f.rows, d.alpha, d.h, d.mu, d.eta, d.rate, d.cutoff, 2 ^ d.bits,
    d.up, d.down, d.bis, d.it, gs⟩

/-- Compare the bit count with a prepaid allowance before drawing. -/
def generate {v : ℕ} (limit t : ℕ) (f : Family v) (d : Settings V) :
    Method (Answer V) (Option (Ticket V)) := do
  if d.cost t ≤ limit then
    let bit : Method (Answer V) (Fin 2) := Method.ask (R := Answer V) .bit
    let gs ← Gen.repeatDraw (Coin.pairs bit d.bits d.it) t
    pure (some (assemble f d gs))
  else pure none

/-- The solver retries independently of all outcomes of the hierarchy. -/
def supply (a limit : ℕ) (r : Request V) : Method (Answer V) (Option (Ticket V)) := do
  let f : Option (Family (r.n + r.m)) ← Method.ask (R := Answer V) (.cuts r)
  match f with
  | none => pure none
  | some rows =>
    let d ← Method.ask (R := Answer V) (.settings ⟨r.m, r.ell, r.left, rows.count⟩)
    generate limit ((a + 15) * r.ell) rows d

/-- Replace a numerical ticket request by two services and binary draws. -/
def lower (a limit : ℕ) : Method.Reduction (Reply V) (Answer V)
  | .inl q => Method.ask (R := Answer V) (.op q)
  | .inr r => supply a limit r

end BlockFlow.Impl.Sampling
