import BlockFlow.Impl.Build.Scatter
import Engine.Library.RowMarks

/-!
# Two scans and one scratch table per cut

Paint the listed positions, consume the same marks in both scans,
then clear just those positions before the next cut. The open tables
remain in reverse order across the whole traversal.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

def cut (resBal : Fin n → V) (resCap : Fin m → V) (k : Fin L) (zero : V)
    (mark : Fin (n + m) → Bool) (s : Entries V m J L K) :
    Method (OpRet V) (V × Entries V m J L K) := do
  let st ← width x resBal resCap mark zero zero false (x.cuts k)
  let active := !(x.cuts k).isEmpty
  let g ← l3a_cond active (do
    let q ← l3a_div st.2.1 st.1
    l3a_div q x.h) zero
  let neg ← l3a_cond active (l3a_sub zero st.1) zero
  let a ← l3a_cond active (scatter x k mark st.1 neg s (x.cuts k)) s
  pure (g, a)

-- Sketch: Observe the second pass only after using the exact first-pass
-- equality. The empty row does no arithmetic after the first pass.
theorem cut_eq (resBal : Fin n → V) (resCap : Fin m → V) (k : Fin L) (zero : V)
    (s : Entries V m J L K) :
    Method.Exposes (fun z => (z.1, z.2.view))
      (cut x resBal resCap k zero (member x k) s)
      (l3a_processCut x resBal resCap k zero s.view.1 s.view.2) := by
  unfold cut l3a_processCut
  rw [width_eq]
  apply Method.Exposes.same
  intro st
  apply Method.Exposes.same
  intro g
  apply Method.Exposes.same
  intro neg
  exact Method.Exposes.bind (conditional _ s (scatter_eq x k st.1 neg s (x.cuts k)))
    fun _ => Method.Exposes.ret rfl

def cuts (resBal : Fin n → V) (resCap : Fin m → V) (zero : V)
    (ks : List (Fin L)) (scratch : Vector Bool (n + m)) (s : State V m J L K) :
    Method (OpRet V) (State V m J L K) :=
  match ks with
  | [] => pure s
  | k :: rest => do
    let bits := RowMarks.paint true (x.cuts k) scratch
    let z ← cut x resBal resCap k zero (Method.readVector bits) s.1
    cuts resBal resCap zero rest (RowMarks.paint false (x.cuts k) bits)
      (z.2, s.2.set (l3a_pCut (J := J) k).val z.1)

-- Sketch: Paint realizes membership even with repeated keys. Clearing
-- restores the empty scratch vector, so the induction needs no relation
-- on stale bits. The scalar result is stored by a single indexed write.
theorem cuts_eq (resBal : Fin n → V) (resCap : Fin m → V) (zero : V)
    (ks : List (Fin L)) (s : State V m J L K) :
    Method.Exposes observe
      (cuts x resBal resCap zero ks (Vector.replicate (n + m) false) s)
      (l3a_cutLoop x resBal resCap zero ks (observe s).1 (observe s).2.1 (observe s).2.2) := by
  induction ks generalizing s with
  | nil => exact Method.Exposes.ret rfl
  | cons k ks ih =>
    have he : Method.readVector (RowMarks.paint true (x.cuts k)
        (Vector.replicate (n + m) false)) = member x k := by
      funext i
      simp [Method.readVector, RowMarks.get_paint, member]
    simp only [cuts, l3a_cutLoop, he, RowMarks.clear_paint]
    refine (cut_eq x resBal resCap k zero s.1).bind ?_
    intro z
    have h := ih (z.2, s.2.set (l3a_pCut (J := J) k).val z.1)
    simp only [observe, Method.readVector_set] at h
    exact h

end BlockFlow.Impl.Build
