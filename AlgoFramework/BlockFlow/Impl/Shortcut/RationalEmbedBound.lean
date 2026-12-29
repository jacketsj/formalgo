import BlockFlow.Impl.Shortcut.RationalGlobalBound
import BlockFlow.Impl.Shortcut.Embed
import BlockFlow.Gen.GridBound

/-!
# Width of signed-flow embedding

The flow may be signed. Its positive oriented records carry absolute
values of existing entries, while terminal records retain positive
amounts. A common denominator and magnitude bound for the input
thus suffice for the entire initial sparse embedding.
-/

namespace BlockFlow.Impl.Shortcut

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Gen.Shortcut

variable {V X A : Type} {n m D M d l : ℕ}

-- Sketch: Exact comparison emits only a nonnegative existing amount.
theorem positiveEmit_bounded {a : ℚ} (ha : GridBound D M a) (u v : V) :
    RatPost (positiveEmit (0 : ℚ) a u v)
      (fun out => ∀ r, out = some r → r.Bounded D M) := by
  unfold positiveEmit
  intro out ho
  simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, evalRat_pure] at ho
  cases h : decide (a ≤ 0)
  · simp only [h, if_false, Option.some.injEq] at ho
    subst out
    intro r hr
    obtain rfl := Option.some.inj hr
    have hpos : 0 ≤ a := le_of_not_ge (of_decide_eq_false h)
    exact ⟨ha.1,hpos,by simpa [abs_of_nonneg hpos] using ha.2⟩
  · simp [h] at ho
    subst out
    simp

-- Sketch: The only comparison checks the input amount and zero.
theorem positiveEmit_trace {a : ℚ} (ha : RatWidth d a) (hz : RatWidth d 0) (u v : V) :
    RatWidthTrace d (positiveEmit (0 : ℚ) a u v) := by
  unfold positiveEmit
  exact (ratWidthTrace_ask d (.le a 0) ⟨ha,hz⟩).bind (post := fun _ => True)
    (fun _ _ => trivial) fun _ _ => RatTrace.pure _

-- Sketch: A nonnegative flow is handled directly. Reversed flow
-- negates its signed amount and hence also fits the checked bound.
theorem edgeEmit_bounded (G : Digraph n m) (f : Fin m → ℚ)
    (e : Fin m) (h : GridBound D M (f e)) :
    RatPost (edgeEmit G f 0 e) (fun out => ∀ r, out = some r → r.Bounded D M) := by
  unfold edgeEmit
  split
  · exact RatPost.pure (by simp)
  · by_cases hp : 0 ≤ f e
    · refine RatPost.atValue true (by simp [evalRat_ask,replyRat,hp]) ?_
      exact positiveEmit_bounded h _ _
    · refine RatPost.atValue false (by simp [evalRat_ask,replyRat,hp]) ?_
      simp only [Bool.false_eq_true, if_false]
      refine RatPost.atValue (-f e) (by simp [evalRat_ask,replyRat]) ?_
      refine RatPost.pure ?_
      intro r hr
      obtain rfl := Option.some.inj hr
      have hn : 0 ≤ -f e := neg_nonneg.mpr (le_of_not_ge hp)
      exact ⟨h.1.neg,hn,by simpa [abs_of_nonpos (le_of_not_ge hp)] using h.2⟩

-- Sketch: Every possible branch compares or subtracts the checked
-- signed amount and zero. The forward branch adds one comparison.
theorem edgeEmit_trace (G : Digraph n m) (f : Fin m → ℚ)
    (e : Fin m) (h : RatWidth d (f e)) (hz : RatWidth d 0) :
    RatWidthTrace d (edgeEmit G f 0 e) := by
  unfold edgeEmit
  split
  · exact RatTrace.pure _
  · refine (ratWidthTrace_ask d (.le 0 (f e)) ⟨hz,h⟩).bind (post := fun _ => True)
      (fun _ _ => trivial) fun b _ => ?_
    cases b
    · exact (ratWidthTrace_ask d (.sub 0 (f e)) ⟨hz,h⟩).bind
        (post := fun _ => True) (fun _ _ => trivial) fun _ _ => RatTrace.pure _
    · exact positiveEmit_trace h hz _ _

-- Sketch: Concatenation of one optional and the remaining emitted
-- list preserves an arbitrary per-record property.
theorem collectM_post (emit : X → Method (OpRet ℚ) (Option A)) (xs : List X) (P : A → Prop)
    (h : ∀ x, RatPost (emit x) (fun out => ∀ a, out = some a → P a)) :
    RatPost (collectM emit xs) (fun out => ∀ a ∈ out, P a) := by
  induction xs with
  | nil => exact RatPost.pure (by simp)
  | cons x xs ih =>
    unfold collectM
    refine (h x).bind fun out hout => ih.bind fun rest hr => RatPost.pure ?_
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · cases out with
      | none => simp at ha
      | some b =>
        obtain rfl := List.mem_singleton.mp ha
        exact hout a rfl
    · exact hr a ha

-- Sketch: All emitted records use the supplied trace bound, and
-- the concatenation makes no additional scalar requests.
theorem collectM_trace (emit : X → Method (OpRet ℚ) (Option A)) (xs : List X)
    (h : ∀ x, RatWidthTrace d (emit x)) : RatWidthTrace d (collectM emit xs) := by
  induction xs with
  | nil => exact RatTrace.pure _
  | cons x xs ih =>
    unfold collectM
    exact (h x).bind (post := fun _ => True) (fun _ _ => trivial) fun _ _ =>
      ih.bind (post := fun _ => True) (fun _ _ => trivial) fun _ _ => RatTrace.pure _

-- Sketch: All three scans emit checked records and concatenate.
theorem initialRecords_bounded (G : Digraph n m) (f : Fin m → ℚ) (s t : Fin n → ℚ)
    (hf : ∀ e, GridBound D M (f e)) (hs : ∀ v, GridBound D M (s v))
    (ht : ∀ v, GridBound D M (t v)) :
    RatPost (initialRecords G f s t) (fun es => ∀ a ∈ es, a.Bounded D M) := by
  unfold initialRecords
  refine RatPost.atValue (0 : ℚ) rfl ?_
  refine (collectM_post (edgeEmit G f 0) _ _ (fun e => edgeEmit_bounded G f e (hf e))).bind
    fun es he => ?_
  refine (collectM_post (sourceEmit s 0) _ _ (fun v => positiveEmit_bounded (hs v) _ _)).bind
    fun ss hss => ?_
  refine (collectM_post (sinkEmit t 0) _ _ (fun v => positiveEmit_bounded (ht v) _ _)).bind
    fun ts hts => RatPost.pure ?_
  intro a ha
  simp only [List.mem_append] at ha
  rcases ha with (ha | ha) | ha
  · exact he a ha
  · exact hss a ha
  · exact hts a ha

-- Sketch: The common zero constant and the three per-entry
-- comparison/negation traces fit the same input width.
theorem initialRecords_trace (G : Digraph n m) (f : Fin m → ℚ) (s t : Fin n → ℚ)
    (hf : ∀ e, RatWidth d (f e)) (hs : ∀ v, RatWidth d (s v))
    (ht : ∀ v, RatWidth d (t v)) (hz : RatWidth d 0) :
    RatWidthTrace d (initialRecords G f s t) := by
  unfold initialRecords
  refine (ratWidthTrace_ask d (.const 0) hz).atValue rfl ?_
  refine (collectM_trace (edgeEmit G f 0) _ (fun e => edgeEmit_trace G f e (hf e) hz)).bind
    (post := fun _ => True) (fun _ _ => trivial) fun _ _ => ?_
  refine (collectM_trace (sourceEmit s 0) _ (fun v => positiveEmit_trace (hs v) hz _ _)).bind
    (post := fun _ => True) (fun _ _ => trivial) fun _ _ => ?_
  exact (collectM_trace (sinkEmit t 0) _ (fun v => positiveEmit_trace (ht v) hz _ _)).bind
    (post := fun _ => True) (fun _ _ => trivial) fun _ _ => RatTrace.pure _

end BlockFlow.Impl.Shortcut
