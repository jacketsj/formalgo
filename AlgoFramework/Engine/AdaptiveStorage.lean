import Engine.Fuel
import Engine.Calibrate
import Engine.Survey
import Engine.ReserveTrial
import Engine.ServiceKernel

/-! A service with private storage need not know its future cost.
A read-only survey chooses an adequate capacity using only the public
requests. The final pass can then reuse the ordinary batch implementation.
The expansion preserves the replies of each individual conversation. -/

namespace Engine
namespace Scratch
open Kernel
variable {I O S T : Type} [Inhabited I]
  {p : Kernel (S × I) (S × O)} {q : Kernel ((S × I) × Nat) ((S × O) × Nat)}
  {initial : S} {rep : Reserve S T} {init : Kernel (List I × Nat) (List I × T)}
  {probed : Kernel ((List I × T) × Nat) ((List I × T) × Nat)}
  {actual : Kernel (List I × T) (List O × T)}
  {c b r v a w : Nat}

/-- The implementation constant depends only on the three component
certificates, independently of the requests and their cost. -/
def overhead (c b r v a w : Nat) : Nat :=
  let f := 2 * c + 3
  let test := b * (r * f + 1) + v * f + 3
  let run := b * (a + 1) + w + 2
  4 * (2 * test + 8) + 3 + 3 * run

theorem adaptive (h : Scratch initial rep init b) (clock : Fuel p q c)
    (estimate : Buffered (((Reserve.same (List I)).prod rep).prod (Reserve.same Nat))
      (((Reserve.same (List I)).prod rep).prod (Reserve.same Nat))
      (survey q) probed r v)
    (execute : Buffered ((Reserve.same (List I)).prod rep) ((Reserve.same (List O)).prod rep)
      p.batch actual a w) :
    Expansion (p.serve initial)
      (calibrate_then (trial init probed (r * (2 * c + 3))) (finish init actual a))
      (overhead c b r v a w) where
  run := by
    rintro xs ys k ⟨⟨zs, s⟩, _, _, ⟨_, _, j, ⟨rfl, rfl⟩, conv, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    change Conversation p initial xs s ys j at conv
    have test : ∀ n, 0 < n →
        (trial init probed (r * (2 * c + 3))).Meets (xs, n)
          (fun z => z.1 = xs ∧ (z.2 ≠ 0 ↔ j < n))
          ((b * (r * (2 * c + 3) + 1) + v * (2 * c + 3) + 3) * (n + 1)) := by
      intro n _
      obtain ⟨u, k, hr, ht⟩ := conv.survey clock.run n
      exact h.try_meets estimate ⟨((xs, u), n - j), k, hr, ⟨rfl, rfl⟩, ht⟩
    have final : ∀ n, j < n →
        (finish init actual a).Meets (xs, n) (fun z => z = ys)
          ((b * (a + 1) + w + 2) * (n + 1)) := by
      intro n hn
      exact h.finish_meets execute ⟨(ys, s), j, conv, rfl, Nat.le_of_lt hn⟩
    obtain ⟨_, k, run, rfl, le⟩ := meets_calibrate_then _ _ xs j _ _ test final
    exact ⟨k, run, Nat.le_trans le (Nat.mul_le_mul_left (overhead c b r v a w) (by omega))⟩

end Scratch
end Engine
