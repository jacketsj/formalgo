import BlockFlow.Impl.Build.Cuts
import BlockFlow.Impl.Build.WidthWork
import BlockFlow.Impl.Build.ScatterWork
import Engine.Library.RowMarksPlan

/-!
# Measured marked cut sweeps

Both sparse cut passes visit the actual supplied incidence lists.
One shared scratch vector is painted and cleared around each cut,
with no dense allocation or scan between successive rows.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
variable (resBal : Fin n → V) (resCap : Fin m → V) (zero : V)

/-- Run the measured width and scatter passes with their exact
scalar control, returning both new tables and price gradient. -/
def cutWork (k : Fin L) (mark : Fin (n + m) → Bool) (s : Entries V m J L K) :
    Method (OpRet V) (Charged (V × Entries V m J L K)) := do
  let st ← widthWork x resBal resCap mark (zero,zero,false) (x.cuts k)
  let active := !(x.cuts k).isEmpty
  let g ← l3a_cond active (do
    let q ← l3a_div st.value.2.1 st.value.1
    l3a_div q x.h) zero
  let neg ← l3a_cond active (l3a_sub zero st.value.1) zero
  let a ← l3a_cond active
    (scatterWork x k mark st.value.1 neg s (x.cuts k)) (Charged.free s)
  pure ⟨(g,a.value), st.cost + a.cost + 6⟩

/-- The measured cut is the existing indexed cut on every reply path. -/
-- Sketch: Project the width result first, and then project the
-- conditional scatter at its actual numerical accumulators.
theorem cutWork_erase (k : Fin L) (mark : Fin (n + m) → Bool) (s : Entries V m J L K) :
    Charged.value <$> cutWork x resBal resCap zero k mark s =
      cut x resBal resCap k zero mark s := by
  unfold cutWork cut
  rw [← widthWork_erase x resBal resCap mark (zero,zero,false) (x.cuts k)]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext st
  congr 1
  funext g
  congr 1
  funext neg
  cases ha : !(x.cuts k).isEmpty with
  | false => rfl
  | true =>
    simp only [l3a_cond, if_true]
    have he := scatterWork_erase x k mark st.value.1 neg s (x.cuts k)
    rw [← he]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]

/-- The first and second passes and constant-size arithmetic
dispatch cost linearly in the supplied incidence span. -/
-- Sketch: A skipped scatter costs zero; otherwise use its bound.
theorem cutWork_cost (k : Fin L) (mark : Fin (n + m) → Bool) (s : Entries V m J L K) :
    (cutWork x resBal resCap zero k mark s).Ensures (fun z =>
      z.cost ≤ 38 * span x (x.cuts k) + 6) := by
  unfold cutWork
  rw [Method.ensures_bind]
  refine (widthWork_cost x resBal resCap mark (zero,zero,false) (x.cuts k)).weaken ?_
  intro st hst
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro g
  rw [Method.ensures_bind]
  apply Method.any_reply
  intro neg
  cases ha : !(x.cuts k).isEmpty
  · simp [l3a_cond, Charged.free]
    omega
  · simp only [l3a_cond, if_true, Method.ensures_bind]
    apply (scatterWork_cost x k mark st.value.1 neg s (x.cuts k)).weaken
    intro a ha'
    simp only [Method.ensures_pure]
    omega

/-- Charge the actual marked row schedule, reusing the scratch vector. -/
def cutsWork : List (Fin L) → Vector Bool (n + m) → State V m J L K →
    Method (OpRet V) (Charged (State V m J L K))
  | [], _, s => pure (Charged.free s)
  | k :: ks, scratch, s => do
    let marked := RowMarks.paintPlan true (x.cuts k) scratch
    let z ← cutWork x resBal resCap zero k (Method.readVector marked.value) s.1
    let cleared := RowMarks.paintPlan false (x.cuts k) marked.value
    let r ← cutsWork ks cleared.value (z.value.2, s.2.set (l3a_pCut (J := J) k).val z.value.1)
    pure ⟨r.value, marked.cost + z.cost + cleared.cost + r.cost + 3⟩

/-- Projection of the full measured sweep recovers the same scratch
updates and scalar method. -/
-- Sketch: Use the local paint values and measured cut erasure,
-- then induct over the remaining supplied row keys.
theorem cutsWork_erase (ks : List (Fin L)) (scratch : Vector Bool (n + m))
    (s : State V m J L K) :
    Charged.value <$> cutsWork x resBal resCap zero ks scratch s =
      cuts x resBal resCap zero ks scratch s := by
  induction ks generalizing scratch s with
  | nil => rfl
  | cons k ks ih =>
    simp only [cutsWork, cuts, RowMarks.paintPlan_value, ← bind_pure_comp, bind_assoc, pure_bind]
    rw [← cutWork_erase x resBal resCap zero k _ s.1]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    congr 1
    funext z
    rw [bind_pure_comp]
    exact ih _ _

/-- Every row pays for both paint lists and the measured cut passes. -/
-- Sketch: Cut-list length is bounded by the span; sum the local
-- fee and propagate the remaining scratch and state.
theorem cutsWork_cost (ks : List (Fin L)) (scratch : Vector Bool (n + m))
    (s : State V m J L K) :
    (cutsWork x resBal resCap zero ks scratch s).Ensures (fun z =>
      z.cost ≤ (ks.map fun k => 42 * span x (x.cuts k) + 9).sum) := by
  induction ks generalizing scratch s with
  | nil => simp [cutsWork]
  | cons k ks ih =>
    have hlen : (x.cuts k).length ≤ span x (x.cuts k) := by
      unfold span
      induction x.cuts k with
      | nil => simp
      | cons u us ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    simp only [cutsWork, Method.ensures_bind, RowMarks.paintPlan_cost, List.map_cons,
      List.sum_cons]
    refine (cutWork_cost x resBal resCap zero k _ s.1).weaken ?_
    intro z hz
    refine (ih _ _).weaken ?_
    intro r hr
    simp only [Method.ensures_pure]
    omega

end BlockFlow.Impl.Build
