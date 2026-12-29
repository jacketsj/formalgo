import BlockFlow.Impl.Shortcut.RationalStoreBound
import BlockFlow.Impl.Shortcut.Local

/-!
# Bounded rational pairing and local elimination

The chosen two live handles have the common record bound. A splice
transforms them into equally bounded records. Inductively every local
pairing uses operands of the same original width, independently of
its surgery allowance.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen

variable {V : Type} [DecidableEq V] {k D M d m : ℕ}
variable (idx : V ↪ Fin k)

-- Sketch: The two cleaned head lookups return checked records;
-- erasure and insertion preserve the store invariant.
theorem pairStep_bounded (s : Store ℚ V k) (v : V) (h : s.Bounded D M) :
    RatPost (pairStep idx s v) (fun out => ∀ p, out = some p → p.store.Bounded D M) := by
  unfold pairStep
  let t := s.trimAdj idx true v
  let u := t.1.trimAdj idx false v
  have hu : u.1.Bounded D M := (h.trimAdj idx true v).trimAdj idx false v
  dsimp only
  cases hi : ((s.trimAdj idx true v).1.trimAdj idx false v).1.headRecord idx true v with
  | none => exact RatPost.pure (by simp)
  | some pa =>
    obtain ⟨i,a⟩ := pa
    cases hj : ((s.trimAdj idx true v).1.trimAdj idx false v).1.headRecord idx false v with
    | none => exact RatPost.pure (by simp)
    | some pb =>
      obtain ⟨j,b⟩ := pb
      refine (Record.splice_bounded a b (hu.headRecord idx true v hi)
        (hu.headRecord idx false v hj)).bind fun es he => RatPost.pure ?_
      intro p hp
      obtain rfl := Option.some.inj hp
      exact ((hu.erase idx i a).erase idx j b).insertAll idx es he

-- Sketch: Successful head lookups supply the two bounded amounts
-- to the splice trace. No other arithmetic is performed here.
theorem pairStep_trace (s : Store ℚ V k) (v : V) (h : s.Bounded D M)
    (hD : 0 < D) (hd : D ≤ 2 ^ d) (hm : M ≤ 2 ^ m) :
    RatWidthTrace (d+m+1) (pairStep idx s v) := by
  unfold pairStep
  let t := s.trimAdj idx true v
  let u := t.1.trimAdj idx false v
  have hu : u.1.Bounded D M := (h.trimAdj idx true v).trimAdj idx false v
  dsimp only
  cases hi : ((s.trimAdj idx true v).1.trimAdj idx false v).1.headRecord idx true v with
  | none => exact RatTrace.pure _
  | some pa =>
    obtain ⟨i,a⟩ := pa
    cases hj : ((s.trimAdj idx true v).1.trimAdj idx false v).1.headRecord idx false v with
    | none => exact RatTrace.pure _
    | some pb =>
      obtain ⟨j,b⟩ := pb
      have ha := AmountBound.width (hu.headRecord idx true v hi) hD hd hm
      have hb := AmountBound.width (hu.headRecord idx false v hj) hD hd hm
      exact (Record.splice_trace a b ha hb).bind (post := fun _ => True)
        (fun _ _ => trivial) fun _ _ => RatTrace.pure _

-- Sketch: Only the returned store is threaded through the local
-- pairing loop. Its unchanged bound supports the recursive call.
theorem localRun_bounded (v : V) (s : Store ℚ V k) (budget : ℕ) (h : s.Bounded D M) :
    RatPost (localRun idx v s budget) (fun out => ∀ p, out = some p → p.store.Bounded D M) := by
  induction budget generalizing s with
  | zero =>
    by_cases hz : s.degree idx v = 0
    · rw [localRun_zero idx v s _ hz]
      exact RatPost.pure (by intro p hp; cases Option.some.inj hp; exact h)
    · simp only [localRun,hz,if_false]
      exact RatPost.pure (by simp)
  | succ b ih =>
    by_cases hz : s.degree idx v = 0
    · rw [localRun_zero idx v s _ hz]
      exact RatPost.pure (by intro p hp; cases Option.some.inj hp; exact h)
    · simp only [localRun,hz,if_false]
      refine (pairStep_bounded idx s v h).bind fun out hout => ?_
      cases out with
      | none => exact RatPost.pure (by simp)
      | some p =>
        refine (ih p.store (hout p rfl)).bind fun rest hr => RatPost.pure ?_
        cases rest with
        | none => simp
        | some r =>
          intro result he
          cases Option.some.inj he
          exact hr r rfl

-- Sketch: The initial checked store supplies the first pairing
-- trace; the resulting store's postcondition supplies the recursive
-- trace. Count bounds have no effect on operand widths.
theorem localRun_trace (v : V) (s : Store ℚ V k) (budget : ℕ) (h : s.Bounded D M)
    (hD : 0 < D) (hd : D ≤ 2 ^ d) (hm : M ≤ 2 ^ m) :
    RatWidthTrace (d+m+1) (localRun idx v s budget) := by
  induction budget generalizing s with
  | zero =>
    by_cases hz : s.degree idx v = 0 <;> simp only [localRun,hz,if_true,if_false] <;>
      exact RatTrace.pure _
  | succ b ih =>
    by_cases hz : s.degree idx v = 0
    · rw [localRun_zero idx v s _ hz]; exact RatTrace.pure _
    · simp only [localRun,hz,if_false]
      refine (pairStep_trace idx s v h hD hd hm).bind (pairStep_bounded idx s v h)
        fun out hout => ?_
      cases out with
      | none => exact RatTrace.pure _
      | some p =>
        exact (ih p.store (hout p rfl)).bind (post := fun _ => True)
          (fun _ _ => trivial) fun _ _ => RatTrace.pure _

end BlockFlow.Impl.Shortcut
