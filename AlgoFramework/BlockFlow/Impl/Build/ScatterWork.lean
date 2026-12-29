import BlockFlow.Impl.Build.Growth
import Engine.MethodFoldWork

/-!
# Measured second cut pass

The same indexed membership tests select at most two inserts per
incidence or midpoint. Retain their local work even for internal
edges where no scalar operation or table insertion is needed.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
variable (k : Fin L) (mark : Fin (n + m) → Bool) (W negW : V)

/-- Charge each incidence, including both potential constant-size
record insertions. -/
def scatterIncWork (v : Fin n) (s : Entries V m J L K) (es : List (Fin m)) :
    Method (OpRet V) (Charged (Entries V m J L K)) :=
  Method.foldWork
    (fun st e => Method.localWork 16 (scatterInc x k mark negW v st [e]))
    es (Charged.free s)

/-- The metered fold traverses exactly the original incidence order. -/
-- Sketch: Peel the two conditional inserts at each head.
theorem scatterIncWork_erase (v : Fin n) (s : Entries V m J L K) (es : List (Fin m)) :
    Charged.value <$> scatterIncWork x k mark negW v s es =
      scatterInc x k mark negW v s es := by
  rw [scatterIncWork, Method.foldWork_erase]
  simp only [Method.localWork_erase]
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldlM_cons, scatterInc, bind_assoc, pure_bind]
    congr 1
    funext a
    congr 1
    funext b
    exact ih b

-- Sketch: Sum the local insertion and loop allowance.
theorem scatterIncWork_cost (v : Fin n) (s : Entries V m J L K) (es : List (Fin m)) :
    (scatterIncWork x k mark negW v s es).Ensures (fun z => z.cost ≤ 17 * es.length) := by
  have h := Method.foldWork_cost
    (fun (st : Entries V m J L K) e =>
      Method.localWork 16 (scatterInc x k mark negW v st [e]))
    es (Charged.free s) (fun _ => 16) (fun _ _ => Method.localWork_cost ..)
  exact h.weaken fun _ hz => by simpa [Nat.mul_comm] using hz

/-- Midpoints have two endpoint tests and at most two inserts.
Original vertices invoke their measured incidence scan. -/
def scatterItemWork (s : Entries V m J L K) (u : Fin (n + m)) :
    Method (OpRet V) (Charged (Entries V m J L K)) :=
  match finSumFinEquiv.symm u with
  | .inl v => do
    let st ← scatterIncWork x k mark negW v s (x.inc v)
    pure ⟨st.value, st.cost + 3⟩
  | .inr _ => Method.localWork 16 (scatter x k mark W negW s [u])

-- Sketch: Reproduce the singleton scatter action in both cases.
theorem scatterItemWork_erase (s : Entries V m J L K) (u : Fin (n + m)) :
    Charged.value <$> scatterItemWork x k mark W negW s u =
      scatter x k mark W negW s [u] := by
  unfold scatterItemWork
  split
  next v hv =>
    simp only [scatter, hv, ← bind_pure_comp, bind_assoc, pure_bind]
    rw [bind_pure_comp, scatterIncWork_erase, bind_pure]
  next e he =>
    rw [Method.localWork_erase]

-- Sketch: The original vertex allowance follows its incidence count.
theorem scatterItemWork_cost (s : Entries V m J L K) (u : Fin (n + m)) :
    (scatterItemWork x k mark W negW s u).Ensures (fun z =>
      z.cost ≤ 20 * ((vinc x u).length + 2)) := by
  unfold scatterItemWork
  split
  next v hv =>
    have hu : u = l3a_origIdx (m := m) v := by
      simpa [l3a_origIdx] using congrArg finSumFinEquiv hv
    rw [Method.ensures_bind]
    apply (scatterIncWork_cost x k mark negW v s (x.inc v)).weaken
    intro z hz
    simp only [Method.ensures_pure, hu, vinc, l3a_origIdx,
      finSumFinEquiv_apply_left, Fin.addCases_left]
    omega
  next e he => exact (Method.localWork_cost ..).weaken fun _ hz => by omega

/-- Complete the measured scatter of a cut's supplied positions. -/
def scatterWork (s : Entries V m J L K) (us : List (Fin (n + m))) :
    Method (OpRet V) (Charged (Entries V m J L K)) :=
  Method.foldWork (scatterItemWork x k mark W negW) us (Charged.free s)

/-- The projected final tables agree with the original sparse pass. -/
-- Sketch: Compose singleton scatter actions in the supplied order.
theorem scatterWork_erase (s : Entries V m J L K) (us : List (Fin (n + m))) :
    Charged.value <$> scatterWork x k mark W negW s us =
      scatter x k mark W negW s us := by
  rw [scatterWork, Method.foldWork_erase]
  simp only [scatterItemWork_erase]
  induction us generalizing s with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldlM_cons, scatter]
    cases h : finSumFinEquiv.symm u with
    | inl v =>
      simp only [bind_assoc, pure_bind]
      congr 1
      funext st
      exact ih st
    | inr e =>
      simp only [bind_assoc, pure_bind]
      congr 1
      funext a
      congr 1
      funext b
      exact ih b

/-- The scatter charge grows only with the actual row-incidence span. -/
-- Sketch: The span also covers one loop step per listed position.
theorem scatterWork_cost (s : Entries V m J L K) (us : List (Fin (n + m))) :
    (scatterWork x k mark W negW s us).Ensures (fun z =>
      z.cost ≤ 21 * span x us) := by
  have h := Method.foldWork_cost (scatterItemWork x k mark W negW)
    us (Charged.free s) (fun u => 20 * ((vinc x u).length + 2))
    (scatterItemWork_cost x k mark W negW)
  have hh : (us.map (fun u => 20 * ((vinc x u).length + 2) + 1)).sum ≤
      21 * span x us := by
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
