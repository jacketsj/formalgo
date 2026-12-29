import Engine.Basic
import MachineKit.FunctionPlans

/-! Check that an ordinary callback can use a request directly, preserve a
field of every row and account for both the reply and the visited prefix.
The caller owns the list throughout the stream. -/
namespace Bench.CapturedScan
open Engine

abbrev Cells := List (Nat × Nat)
def step (n b : Nat) (a : Nat × Nat) : (Nat × Nat) × Nat × Bool :=
  if a.2 < n then ((a.1, a.2+1), b + 1, true) else (a, b, false)

abbrev Param := Nat × Cells
abbrev Batch := List Nat × Param

def setup (p : Param) : Charged Cells := .free p.2
def update (s : Cells) (n : Nat) := editPrefix (step n) 0 s

def count (s : Cells) : Nat := (s.map Prod.snd).sum
def look (s : Cells) := (s.map Prod.fst, count s)

def okRows (M : Nat) (s : Cells) := ∀ a ∈ s, a.2 ≤ M
def good (x : Batch) : Prop :=
  (∀ n ∈ x.1, n ≤ x.2.1) ∧ okRows x.2.1 x.2.2
def inv (x : Batch) (s : Cells) := okRows x.2.1 s ∧ s.length = x.2.2.length

def behavior (p : Param) : Protocol Nat Nat (List Nat × Nat) where
  initial := look p.2
  step _ old reply after := after.1 = old.1 ∧ after.2 = old.2 + reply

def bound (x : Batch) := x.2.2.length * x.2.1
def work (x : Batch) := bound x + x.1.length

theorem cost (x : Batch) (s : Cells) (hs : inv x s) : count s ≤ bound x := by
  have h := List.sum_le_sum (l := s) (f := Prod.snd) (g := fun _ => x.2.1) hs.1
  simpa [count, bound, hs.2] using h

theorem ok : (service setup update).batch.RunsFor good
    (fun x ys => (behavior x.2).accepts x.1 ys) work := by
  refine service.progressFor (setup := bound) 1 look inv count ?_ ?_ ?_
  · intro x s _ hs
    simpa [setup] using cost x s hs
  · intro x hx
    exact ⟨⟨hx.2, rfl⟩, rfl⟩
  · intro x hx s n hs hn
    have h := hx.1 n hn
    refine ⟨⟨?_, (editPrefix.value_length ..).trans hs.2⟩, ⟨?_, ?_⟩, ?_⟩
    · exact editPrefix.maintain (step n) (fun a => a.2 ≤ x.2.1)
        (by intros; unfold step; split <;> simp <;> omega) 0 hs.1
    · exact editPrefix.map_eq (step n) Prod.fst (by intros; unfold step; split <;> rfl) 0 s
    · exact editPrefix.balance (step n) Prod.snd id
        (by intros; unfold step; split <;> simp; omega) 0 s
    · exact editPrefix.cost_le_progress (step n) Prod.snd
        (by intros; unfold step; split <;> simp) 0 s

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
build_all checked from ok
#machine_check checked.word
#machine_check checked.integer
#machine_check checked.real

end Bench.CapturedScan
