import BlockFlow.Impl.Fair.GridActions
import BlockFlow.Impl.Fair.Advance

/-!
# Grid of the residual box and its cut sums

Both orientations use signed capacity differences on the current
flow grid. The decision to freeze an edge only replaces entries by
zero. Summing a directed cut therefore stays on that same grid.
-/

namespace BlockFlow.Impl.Fair.Grid

open Engine BlockFlow.Spec BlockFlow.Gen

variable {n m L D E : ℕ}

variable (G : Digraph n m) {c f : Fin m → ℚ}

theorem edge {a b : ℚ} (ha : Denom D a) (hb : Denom D b) (k : ℚ) (s t : Bool) :
    RatPost (boxEdge a b 0 k s t) (fun y => Denom D y.1 ∧ Denom D y.2) := by
  unfold boxEdge
  refine RatPost.next fun h => ?_
  split
  · exact RatPost.pure ⟨Denom.zero _, Denom.zero _⟩
  · refine (sub ha hb).bind fun _ hd => ?_
    exact (add ha hb).bind fun _ hu => RatPost.pure ⟨hd, hu⟩

theorem box (hc : On D c) (hf : On D f) (S : Vector Bool n) (θ : ℚ) :
    RatPost (boxM G c f S θ) (BoxOn D) := by
  unfold boxM
  refine RatPost.atValue (0 : ℚ) rfl ?_
  refine RatPost.next fun _ => RatPost.next fun k => ?_
  refine (RatPost.gather (P := fun y : ℚ × ℚ => Denom D y.1 ∧ Denom D y.2)
    ⟨zero, zero⟩ (fun e => edge (hc e) (hf e) k
      S[(G.tail e).val] S[(G.head e).val])).bind fun y hy => ?_
  exact RatPost.pure ⟨fun e => (hy e).1, fun e => (hy e).2⟩

theorem residual {u : BoxData ℚ m} (h : BoxOn D u) (S : Vector Bool n) :
    RatPost (residualM G u S) (Denom D) := by
  unfold residualM
  refine RatPost.atValue (0 : ℚ) rfl ?_
  refine RatPost.fold ?_ (Denom.zero D) _
  intro a e ha
  refine add ha ?_
  unfold residualVal
  split_ifs
  · exact h.1 _
  · exact h.2 _
  · exact Denom.zero _

theorem half {a : ℚ} (h : Denom D a) :
    RatPost (Method.ask (R := OpRet ℚ) (.div a 2)) (Denom (D * 2)) := by
  intro q hq
  change some (a / 2) = some q at hq
  rw [← Option.some.inj hq]
  simpa using h.div_nat 2

end BlockFlow.Impl.Fair.Grid
