import BlockFlow.Impl.Build.Tables

/-!
# First cut pass on a marked row

Read each incidence exactly where the reference method does. All
membership tests use a single indexed bit. Repeated vertices or edges
are deliberately kept, including outside the representation invariant.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

def widthInc
    (resCap : Fin m → V) (mark : Fin (n + m) → Bool) (v : Fin n) (w num : V) (has : Bool)
    (es : List (Fin m)) : Method (OpRet V) (V × V × Bool) :=
  match es with
  | [] => pure (w, num, has)
  | e :: rest => do
      let mmem := mark (l3a_midIdx e)
      let isT := decide (x.tail e = v)
      let isH := decide (x.head e = v)
      let num1 ← l3a_cond isH (l3a_sub num (resCap e)) num
      let wh1 ← l3a_cond (isT && !mmem) (do
            let w' ← l3a_add w (x.flow e)
            pure (w', true)) (w, has)
      let wh2 ← l3a_cond (isH && !mmem) (do
            let w' ← l3a_add wh1.1 (x.slack e)
            pure (w', true)) wh1
      widthInc resCap mark v wh2.1 num1 wh2.2 rest

def width
    (resBal : Fin n → V) (resCap : Fin m → V) (mark : Fin (n + m) → Bool)
    (w num : V) (has : Bool) (us : List (Fin (n + m))) :
    Method (OpRet V) (V × V × Bool) :=
  match us with
  | [] => pure (w, num, has)
  | u :: rest =>
      match finSumFinEquiv.symm u with
      | Sum.inl v => do
          let num1 ← l3a_add num (resBal v)
          let st ← widthInc x resCap mark v w num1 has (x.inc v)
          width resBal resCap mark st.1 st.2.1 st.2.2 rest
      | Sum.inr e => do
          let tmem := mark (l3a_origIdx (x.tail e))
          let hmem := mark (l3a_origIdx (x.head e))
          let num1 ← l3a_add num (resCap e)
          let wh1 ← l3a_cond (!tmem) (do
                let w' ← l3a_add w (x.flow e)
                pure (w', true)) (w, has)
          let wh2 ← l3a_cond (!hmem) (do
                let w' ← l3a_add wh1.1 (x.slack e)
                pure (w', true)) wh1
          width resBal resCap mark wh2.1 num1 wh2.2 rest

/-- Specification of the bits for a single cut. -/
def member (k : Fin L) (i : Fin (n + m)) := decide (i ∈ x.cuts k)

-- Sketch: Each midpoint lookup returns the reference predicate, then
-- the induction hypothesis applies to any returned triple.
theorem widthInc_eq (resCap : Fin m → V) (k : Fin L) (v : Fin n)
    (w num : V) (has : Bool) (es : List (Fin m)) :
    widthInc x resCap (member x k) v w num has es =
      l3a_cutIncPass1 x resCap k v w num has es := by
  induction es generalizing w num has with
  | nil => rfl
  | cons e es ih =>
    simp only [widthInc, l3a_cutIncPass1, ih]
    rfl

-- Sketch: Original vertices invoke the incidence lemma. For a midpoint
-- the two marked original endpoints determine the same branches.
theorem width_eq (resBal : Fin n → V) (resCap : Fin m → V) (k : Fin L)
    (w num : V) (has : Bool) (us : List (Fin (n + m))) :
    width x resBal resCap (member x k) w num has us =
      l3a_cutScan1 x resBal resCap k w num has us := by
  induction us generalizing w num has with
  | nil => rfl
  | cons u us ih =>
    simp only [width, l3a_cutScan1, widthInc_eq, ih]
    rfl

end BlockFlow.Impl.Build
