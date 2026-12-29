import MachineKit.Derive

namespace Quota
open MachineKit Formalgo

def update (i x old : ℕ) : ℕ :=
  if old < i * x + x then old + x else old

def firstResponse : IOSpec Input (List ℕ) :=
  ⟨fun p responses =>
    match p.2 with
    | [] => True
    | (_, x) :: _ => ∃ first rest, responses = first :: rest ∧ first ≤ x⟩

theorem firstResponse_correct (p : Input) :
    firstResponse.valid p (run update p) := by
  rcases p with ⟨n, requests⟩
  cases requests with
  | nil => trivial
  | cons request requests =>
    rcases request with ⟨i, x⟩
    change ∃ first rest,
      trace update (Array.replicate n 0) ((i, x) :: requests) = first :: rest ∧ first ≤ x
    simp only [trace]
    split
    · refine ⟨_, _, rfl, ?_⟩
      simp only [Array.getElem_replicate, update, Nat.zero_add]
      split
      · exact Nat.le_refl x
      · exact Nat.zero_le x
    · exact ⟨0, _, rfl, Nat.zero_le x⟩

derive_machine firstResponseMachine from firstResponse_correct
#machine_check firstResponseMachine

derive_machine runMachine for spec update
#machine_check runMachine

example : run update (2, [(1, 3), (1, 2), (1, 2), (5, 6)]) = [3, 5, 5, 0] := by
  decide

end Quota
