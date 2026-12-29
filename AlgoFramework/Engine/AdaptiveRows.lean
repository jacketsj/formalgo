import Engine.ProbeRows
import Engine.ReserveTrial
import Engine.Calibrate
import Engine.Collect
import Engine.ServiceKernel

/-! Reuse the successful trial. One reply table lives outside all
attempts. Every attempt reconstructs its own private working state.
A geometric increase of the allowance pays for all unsuccessful work. -/
namespace Engine.Scratch
open Kernel

variable {I O S T : Type} [Inhabited I] [Inhabited O]
  {p : Kernel (S × I) (S × O)}
  {q : Kernel ((S × I) × Nat) ((S × O) × Nat)}
  {t : Kernel ((T × I) × Nat) ((T × O) × Nat)}
  {initial : S} {rep : Reserve S T}
  {init : Kernel ((List I × List O) × Nat) ((List I × List O) × T)}
  {c b r v : Nat}

/-- Allocate the reply table once. On success just read the answers. -/
def fillReplies (attempt : Kernel ((List I × List O) × Nat) ((List I × List O) × Nat)) :
    Kernel (List I) (List O) :=
  ((allocateRows O List.length).thenDo (calibrate attempt)).map (fun z => z.1.2)

def attemptCost (b r v c : Nat) : Nat :=
  b * (r * (2 * c + 3) + 1) + max 1 v * (2 * c + 3) + 3

/-- The coefficient depends only on the implementation proofs. No
work estimate or capacity needs to be computed by the caller. -/
theorem adaptiveRows (h : Scratch initial rep init b) (clock : Fuel p q c)
    (step : Buffered ((rep.prod (Reserve.same I)).prod (Reserve.same Nat))
      ((rep.prod (Reserve.same O)).prod (Reserve.same Nat)) q t r v) :
    Expansion (p.serve initial)
      (fillReplies (trial init (probeRows t) (r * (2 * c + 3))))
      (4 * (2 * attemptCost b r v c + 8) + 5) where
  run := by
    rintro xs ys k ⟨⟨zs, s⟩, _, _, ⟨_, _, j, ⟨rfl, rfl⟩, conv, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    change Conversation p initial xs s ys j at conv
    let keep := fun z : List I × List O => z.1 = xs ∧ z.2.length = xs.length
    let result := fun z : List I × List O => z.2 = ys
    let attempt := trial init (probeRows t) (r * (2 * c + 3))
    let price := attemptCost b r v c
    have test : ∀ a, keep a → ∀ n, 0 < n → attempt.Meets (a, n)
        (fun z => keep z.1 ∧ (z.2 ≠ 0 ↔ j < n) ∧ (z.2 ≠ 0 → result z.1))
        (price * (n + 1)) := by
      rintro ⟨inputs, out⟩ ⟨hx, room⟩ n _
      change inputs = xs at hx
      subst inputs
      apply h.try_result (f := 2 * c + 3) step.probeRows
      obtain ⟨u, answers, steps, run, len, correct, paid⟩ := conv.probeRows clock out room n
      refine ⟨_, _, run, ⟨⟨rfl, len⟩, ?_, ?_⟩, paid⟩
      · change n - j ≠ 0 ↔ j < n
        omega
      · change n - j ≠ 0 → answers = ys
        exact fun hn => correct (by omega)
    let blank : List O := List.replicate xs.length default
    have ready : keep (xs, blank) := ⟨rfl, List.length_replicate⟩
    obtain ⟨⟨⟨input, out⟩, n⟩, steps, run, good, cost⟩ :=
      meets_calibrate_result attempt (xs, blank) j price keep result ready test
    change out = ys at good
    subst out
    refine ⟨xs.length + 1 + steps + 1, ?_, ?_⟩
    · exact ⟨((input, ys), n), xs.length + 1 + steps, 1,
        ⟨(xs, blank), xs.length + 1, steps, ⟨rfl, rfl⟩, run, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    · have size := conv.length_add_one_le
      have le := Nat.mul_le_mul_left (4 * (2 * price + 8) + 3)
        (show j + 1 ≤ 1 + j + 1 by omega)
      change _ ≤ (4 * (2 * price + 8) + 5) * (1 + j + 1)
      rw [show 4 * (2 * price + 8) + 5 = 4 * (2 * price + 8) + 3 + 2 by omega,
        Nat.add_mul _ 2]
      omega

end Engine.Scratch
