import BlockFlow.Impl.Shortcut.Embed
import BlockFlow.Impl.Shortcut.RationalRecord

/-!
# Rational signed-flow embedding

The exact sign and zero comparisons agree, including zero-weight
and loop removal. The initial edge and terminal scans consequently
emit the same ordered endpoint records with their cast amounts.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen.Shortcut

variable {n m : ℕ} {V : Type}

-- Sketch: Each emitted optional record has the same endpoints and
-- related amount, or both are absent.
theorem positiveEmit_rat {z w a b : _} (hz : ScalarRep z w) (ha : ScalarRep a b) (u v : V) :
    RatLink (OptionRep Record.RatRep) (positiveEmit z a u v) (positiveEmit w b u v) := by
  unfold positiveEmit
  refine (ratLink_le ha hz).bind_eq fun (test : Bool) => ?_
  cases test with
  | true => exact RatLink.pure trivial
  | false => exact RatLink.pure (by simpa [OptionRep, Record.RatRep, Record.toReal, ScalarRep] using ha)

-- Sketch: The loop test and exact sign comparison choose the same
-- orientation; a reversed edge uses the related negation.
theorem edgeEmit_rat (G : Digraph n m) {f : Fin m → ℚ} {g : Fin m → ℝ}
    (hf : IndexedRep ScalarRep f g) {z w : _} (hz : ScalarRep z w) (e : Fin m) :
    RatLink (OptionRep Record.RatRep) (edgeEmit G f z e) (edgeEmit G g w e) := by
  unfold edgeEmit
  split
  · exact RatLink.pure trivial
  · refine (ratLink_le hz (hf e)).bind_eq fun (test : Bool) => ?_
    cases test with
    | true => exact positiveEmit_rat hz (hf e) _ _
    | false => exact (ratLink_sub hz (hf e)).bind fun a b h =>
        RatLink.pure (by simpa [OptionRep, Record.RatRep, Record.toReal, ScalarRep] using h)

-- Sketch: Induct on the shared input list, retaining a represented
-- optional record before appending the remaining represented list.
theorem collectRecords_rat {X : Type} (f : X → Method (OpRet ℚ) (Option (Record ℚ V)))
    (g : X → Method (OpRet ℝ) (Option (Record ℝ V)))
    (h : ∀ x, RatLink (OptionRep Record.RatRep) (f x) (g x)) (xs : List X) :
    RatLink Record.ListRep (collectM f xs) (collectM g xs) := by
  induction xs with
  | nil => exact RatLink.pure rfl
  | cons x xs ih =>
    unfold collectM
    refine (h x).bind fun a b hab => ih.bind fun as bs hlist => ?_
    apply RatLink.pure
    cases a <;> cases b
    · simpa [Record.ListRep] using hlist
    · exact False.elim hab
    · exact False.elim hab
    · simp only [Record.ListRep, Option.toList, List.singleton_append, List.map_cons]
      rw [hab, hlist]

-- Sketch: Three related scans produce related lists in common
-- input order, so the concatenation also commutes with the cast.
theorem initialRecords_rat (G : Digraph n m) {f : Fin m → ℚ} {g : Fin m → ℝ}
    (hf : IndexedRep ScalarRep f g) {s t : Fin n → ℚ} {s' t' : Fin n → ℝ}
    (hs : IndexedRep ScalarRep s s') (ht : IndexedRep ScalarRep t t') :
    RatLink Record.ListRep (initialRecords G f s t) (initialRecords G g s' t') := by
  unfold initialRecords
  refine (ratLink_const 0).bind fun z w hz => ?_
  refine (collectRecords_rat _ _ (edgeEmit_rat G hf hz) (List.finRange m)).bind fun a b hab => ?_
  refine (collectRecords_rat _ _ (fun v => positiveEmit_rat hz (hs v) (.source v : TerminalVertex n) (.inner v))
    (List.finRange n)).bind fun c d hcd => ?_
  refine (collectRecords_rat _ _ (fun v => positiveEmit_rat hz (ht v) (.inner v : TerminalVertex n) (.sink v))
    (List.finRange n)).bind fun p q hpq => ?_
  exact RatLink.pure (by unfold Record.ListRep at *; simp [List.map_append, hab, hcd, hpq])

end BlockFlow.Impl.Shortcut
