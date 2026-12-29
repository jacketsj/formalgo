import BlockFlow.Impl.Shortcut.RationalRecordWidth
import BlockFlow.Spec.RationalWidthTrace

/-!
# Width of sparse elimination records

A record has one nonnegative amount on the common rational grid.
Each splice takes the minimum and keeps a nonnegative difference.
The common grid and the original maximum amount therefore remain
valid through any number of pairings.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen

variable {V : Type} [DecidableEq V] {D M k l : ℕ}

/-- A nonnegative bounded scalar on the common denominator. -/
def AmountBound (D M : ℕ) (a : ℚ) : Prop :=
  Denom D a ∧ 0 ≤ a ∧ a ≤ M

-- Sketch: A retained nonnegative difference stays in the same
-- interval and its denominator divides the common denominator.
theorem AmountBound.sub {a b : ℚ} (ha : AmountBound D M a)
    (hb : AmountBound D M b) (h : b ≤ a) : AmountBound D M (a-b) :=
  ⟨ha.1.sub hb.1, sub_nonneg.mpr h, by linarith [ha.2.2, hb.2.1]⟩

-- Sketch: Nonnegativity turns the magnitude bound into an absolute
-- value bound, so both canonical fields fit the common width.
theorem AmountBound.width {a : ℚ} (h : AmountBound D M a)
    (hD : 0 < D) (hd : D ≤ 2 ^ k) (hm : M ≤ 2 ^ l) : RatWidth (k+l+1) a :=
  h.1.width hD (by rw [abs_of_nonneg h.2.1]; exact h.2.2) hd hm

/-- A shortcut record's scalar field is the only rational field. -/
def Record.Bounded (D M : ℕ) (a : Record ℚ V) : Prop := AmountBound D M a.amount

-- Sketch: Joining keeps exactly the supplied amount, if any.
theorem Record.join_bounded (a b : Record ℚ V) (q : ℚ) (hq : AmountBound D M q) :
    ∀ r ∈ Record.join a b q, r.Bounded D M := by
  unfold Record.join
  split
  · simp
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact hq

-- Sketch: Both exact comparisons choose the smaller record and
-- (if necessary) a nonnegative residual difference.
theorem Record.splice_bounded (a b : Record ℚ V)
    (ha : a.Bounded D M) (hb : b.Bounded D M) :
    RatPost (Record.splice a b) (fun es => ∀ r ∈ es, r.Bounded D M) := by
  unfold Record.splice
  by_cases hab : a.amount ≤ b.amount
  · by_cases hba : b.amount ≤ a.amount
    · intro es he
      simp [← bind_pure_comp, evalRat_bind, evalRat_ask, replyRat, hab, hba] at he
      subst es
      exact Record.join_bounded a b _ ha
    · intro es he
      simp [← bind_pure_comp, evalRat_bind, evalRat_ask, replyRat, hab, hba] at he
      subst es
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact AmountBound.sub hb ha hab
      · exact Record.join_bounded a b _ ha r hr
  · intro es he
    simp [← bind_pure_comp, evalRat_bind, evalRat_ask, replyRat, hab] at he
    subst es
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact AmountBound.sub ha hb (le_of_not_ge hab)
    · exact Record.join_bounded a b _ hb r hr

-- Sketch: The two comparisons and possible subtraction use only
-- the two checked input amounts.
theorem Record.splice_trace (a b : Record ℚ V)
    (ha : RatWidth k a.amount) (hb : RatWidth k b.amount) :
    RatWidthTrace k (Record.splice a b) := by
  unfold Record.splice
  refine (ratWidthTrace_ask k (.le a.amount b.amount) ⟨ha,hb⟩).bind (post := fun _ => True)
    (fun _ _ => trivial) fun ab _ => ?_
  refine (ratWidthTrace_ask k (.le b.amount a.amount) ⟨hb,ha⟩).bind (post := fun _ => True)
    (fun _ _ => trivial) fun ba _ => ?_
  cases ab <;> cases ba
  all_goals first
    | exact RatTrace.pure _
    | exact (ratWidthTrace_ask k (.sub a.amount b.amount) ⟨ha,hb⟩).bind
        (post := fun _ => True) (fun _ _ => trivial) fun _ _ => RatTrace.pure _
    | exact (ratWidthTrace_ask k (.sub b.amount a.amount) ⟨hb,ha⟩).bind
        (post := fun _ => True) (fun _ _ => trivial) fun _ _ => RatTrace.pure _

end BlockFlow.Impl.Shortcut
