import BlockFlow.Impl.Build.Width
import BlockFlow.Impl.Build.Growth
import Engine.MethodFoldWork

/-!
# Measured first cut pass

The scalar operations remain the exact width calculation. A local
step includes both endpoint tests, the one scratch membership
lookup, and a bounded number of accumulator reads. The measured
fold charges even the incidences which issue no numerical request.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

variable (resBal : Fin n → V) (resCap : Fin m → V)
  (mark : Fin (n + m) → Bool)

/-- Each actual incidence carries a bounded local operation charge. -/
def widthIncWork (v : Fin n) (s : V × V × Bool) (es : List (Fin m)) :
    Method (OpRet V) (Charged (V × V × Bool)) :=
  Method.foldWork
    (fun st e => Method.localWork 12 (widthInc x resCap mark v st.1 st.2.1 st.2.2 [e]))
    es (Charged.free s)

/-- The single-incidence action composed over the input gives
the original width recurrence. -/
-- Sketch: Peeling a singleton into the three conditional updates
-- agrees with peeling the same head from the remaining list.
theorem widthIncWork_erase (v : Fin n) (s : V × V × Bool) (es : List (Fin m)) :
    Charged.value <$> widthIncWork x resCap mark v s es =
      widthInc x resCap mark v s.1 s.2.1 s.2.2 es := by
  rw [widthIncWork, Method.foldWork_erase]
  simp only [Method.localWork_erase]
  induction es generalizing s with
  | nil =>
    rcases s with ⟨w,num,has⟩
    rfl
  | cons e es ih =>
    simp only [List.foldlM_cons, widthInc, bind_assoc, pure_bind]
    congr 1
    funext num
    congr 1
    funext wh
    congr 1
    funext wh'
    exact ih (wh'.1, num, wh'.2)

/-- Every supplied incidence incurs the constant local fee,
whether each endpoint is active or not. -/
-- Sketch: Sum the measured-fold allowance.
theorem widthIncWork_cost (v : Fin n) (s : V × V × Bool) (es : List (Fin m)) :
    (widthIncWork x resCap mark v s es).Ensures (fun z => z.cost ≤ 13 * es.length) := by
  have h := Method.foldWork_cost
    (fun (st : V × V × Bool) e =>
      Method.localWork 12 (widthInc x resCap mark v st.1 st.2.1 st.2.2 [e]))
    es (Charged.free s) (fun _ => 12) (fun _ _ => Method.localWork_cost ..)
  exact h.weaken fun _ hz => by simpa [Nat.mul_comm] using hz

/-- The original vertex invokes the measured incidence loop;
a split midpoint uses the constant-size two-endpoint action. -/
def widthItemWork (s : V × V × Bool) (u : Fin (n + m)) :
    Method (OpRet V) (Charged (V × V × Bool)) :=
  match finSumFinEquiv.symm u with
  | .inl v => do
    let num ← l3a_add s.2.1 (resBal v)
    let st ← widthIncWork x resCap mark v (s.1, num, s.2.2) (x.inc v)
    pure ⟨st.value, st.cost + 4⟩
  | .inr _ => Method.localWork 12 (width x resBal resCap mark s.1 s.2.1 s.2.2 [u])

-- Sketch: The endpoint cases reproduce the original singleton action.
theorem widthItemWork_erase (s : V × V × Bool) (u : Fin (n + m)) :
    Charged.value <$> widthItemWork x resBal resCap mark s u =
      width x resBal resCap mark s.1 s.2.1 s.2.2 [u] := by
  unfold widthItemWork
  split
  next v hv =>
    simp only [width, hv, ← bind_pure_comp, bind_assoc, pure_bind]
    congr 1
    funext num
    rw [bind_pure_comp, widthIncWork_erase]
    have he : (fun st : V × V × Bool => (pure (st.1, st.2.1, st.2.2) :
        Method (OpRet V) (V × V × Bool))) = pure := by
      funext st
      rcases st with ⟨a,b,c⟩
      rfl
    rw [he, bind_pure]

  next e he =>
    rw [Method.localWork_erase]

-- Sketch: The incidence fee depends only on the supplied row length.
theorem widthItemWork_cost (s : V × V × Bool) (u : Fin (n + m)) :
    (widthItemWork x resBal resCap mark s u).Ensures (fun z =>
      z.cost ≤ 16 * ((vinc x u).length + 2)) := by
  unfold widthItemWork
  split
  next v hv =>
    have hu : u = l3a_origIdx (m := m) v := by
      simpa [l3a_origIdx] using congrArg finSumFinEquiv hv
    rw [Method.ensures_bind]
    apply Method.any_reply
    intro num
    rw [Method.ensures_bind]
    apply (widthIncWork_cost x resCap mark v (s.1,num,s.2.2) (x.inc v)).weaken
    intro z hz
    simp only [Method.ensures_pure, hu, vinc, l3a_origIdx, finSumFinEquiv_apply_left, Fin.addCases_left]
    omega
  next e he =>
    exact (Method.localWork_cost ..).weaken fun _ hz => by omega

/-- Visit every supplied cut position and its applicable incidences. -/
def widthWork (s : V × V × Bool) (us : List (Fin (n + m))) :
    Method (OpRet V) (Charged (V × V × Bool)) :=
  Method.foldWork (widthItemWork x resBal resCap mark) us (Charged.free s)

/-- Erasure of the measured complete first pass. -/
-- Sketch: The vertex fold composes the same singleton-width actions.
theorem widthWork_erase (s : V × V × Bool) (us : List (Fin (n + m))) :
    Charged.value <$> widthWork x resBal resCap mark s us =
      width x resBal resCap mark s.1 s.2.1 s.2.2 us := by
  rw [widthWork, Method.foldWork_erase]
  simp only [widthItemWork_erase]
  induction us generalizing s with
  | nil =>
    rcases s with ⟨w,num,has⟩
    rfl
  | cons u us ih =>
    simp only [List.foldlM_cons, width]
    cases h : finSumFinEquiv.symm u with
    | inl v =>
      simp only [bind_assoc, pure_bind]
      congr 1
      funext num
      congr 1
      funext st
      exact ih st
    | inr e =>
      simp only [bind_assoc, pure_bind]
      congr 1
      funext num
      congr 1
      funext wh
      congr 1
      funext wh'
      exact ih (wh'.1,num,wh'.2)

/-- The first pass has linear work in the actual row-incidence span. -/
-- Sketch: Sum the per-position allowances; the span includes the
-- loop charge even at an isolated vertex.
theorem widthWork_cost (s : V × V × Bool) (us : List (Fin (n + m))) :
    (widthWork x resBal resCap mark s us).Ensures (fun z =>
      z.cost ≤ 17 * span x us) := by
  have h := Method.foldWork_cost (widthItemWork x resBal resCap mark)
    us (Charged.free s) (fun u => 16 * ((vinc x u).length + 2))
    (widthItemWork_cost x resBal resCap mark)
  have hh : (us.map (fun u => 16 * ((vinc x u).length + 2) + 1)).sum ≤
      17 * span x us := by
    clear h
    induction us with
    | nil => simp [span]
    | cons u us ih =>
      unfold span at ih ⊢
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      omega
  exact h.weaken fun _ hz => by
    simp only [Charged.free_cost, Nat.zero_add] at hz
    omega

end BlockFlow.Impl.Build
