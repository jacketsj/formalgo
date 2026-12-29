import MachineKit.VerifiedCountdown

/-! # Fixed-storage countdown scans

A reusable scan retains its immutable frame and mutates an
accumulator at one index per iteration. Its remaining counter
decreases. If each iteration preserves the original live size
cap, the ordinary verified countdown gives a uniform compiled
loop with all body calls counted.
-/
namespace BlockFlow.Applications.Circuit.Precision.Physical

open Engine MachineKit.Control Formalgo

namespace Scan

abbrev State (P A : Type) := P × A × Nat

variable {P A : Type}

def remaining (s : State P A) : Nat := s.2.2

def flag (_ : State P A) : Nat := 0

def forwardTick (len : P → Nat) (step : P → A → Nat → A) (s : State P A) : State P A :=
  (s.1,step s.1 s.2.1 (len s.1-s.2.2),s.2.2-1)

def reverseTick (step : P → A → Nat → A) (s : State P A) : State P A :=
  (s.1,step s.1 s.2.1 (s.2.2-1),s.2.2-1)

theorem forward_run (len : P → Nat) (step : P → A → Nat → A)
    (p : P) (a : A) (k : Nat) (hk : k ≤ len p) :
    Countdown.run flag (forwardTick len step) k (p,a,k) =
      (p,(List.range' (len p-k) k).foldl (step p) a,0) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run,flag,if_true,forwardTick,Nat.add_sub_cancel]
    rw [ih _ (by omega)]
    have he : List.range' (len p-(k+1)) (k+1) =
        (len p-(k+1)) :: List.range' (len p-k) k := by
      rw [List.range'_succ]
      congr 2
      omega
    rw [he,List.foldl_cons]

theorem reverse_run (step : P → A → Nat → A) (p : P) (a : A) (k : Nat) :
    Countdown.run flag (reverseTick step) k (p,a,k) =
      (p,(List.range k).reverse.foldl (step p) a,0) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.run,flag,if_true,reverseTick,Nat.add_sub_cancel]
    rw [ih,List.range_succ,List.reverse_append,List.reverse_cons,List.reverse_nil]
    simp

section Region

variable [Layout P] [Layout A] [Code P Nat] [Code A Nat]

instance : Growth (remaining (P := P) (A := A)) := by unfold remaining; infer_instance

def stableBound (f : State P A → State P A) (fee : State P A → Nat)
    (hf : ∀ M s, SizeOK M s → SizeOK M (f s)) :
    IterationBound (Kernel.call f fee) where
  cap := Envelope.stable
  inv M _ s := SizeOK M s
  start h := h
  step := by intro M k x y j h hr; obtain ⟨rfl,rfl⟩ := hr; exact hf M x h
  fits _ h := h

def region [Loader (State P A)] [Layout.MetricBound (State P A)]
    (f : State P A → State P A) (b : VerifiedRegion f)
    (test : CheckedProbe (Countdown.more (remaining (P := P) (A := A)) flag))
    (hr : ∀ s, remaining (f s) = remaining s-1)
    (hf : ∀ M s, SizeOK M s → SizeOK M (f s)) :
    VerifiedRegion (Countdown.output remaining flag f) :=
  VerifiedRegion.countdown remaining flag f b test (fun s _ => hr s)
    (stableBound f b.plan.cost hf)

end Region
end Scan
end BlockFlow.Applications.Circuit.Precision.Physical
