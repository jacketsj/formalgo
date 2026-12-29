import BlockFlow.Impl.Build.Width
import BlockFlow.Spec.RationalPost

/-! Ordered oriented half-edge occurrences used by the original cut
sweeps. Each event retains its incidence side and opposite endpoint.
Repeated members and repeated edge incidences remain repeated. -/

namespace BlockFlow.Impl.BuildWords.CutEvents
open Engine BlockFlow.Spec

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)

/-- Half-edge, whether its incident endpoint is the midpoint,
and the opposite split vertex. -/
abbrev Event (n m : Nat) := Fin (m+m) × Bool × Fin (n+m)

def origRecord (v : Fin n) (e : Fin m) : List (Event n m) :=
  (if x.tail e=v then [(Fin.castAdd m e,false,l3a_midIdx e)] else []) ++
  (if x.head e=v then [(Fin.natAdd m e,false,l3a_midIdx e)] else [])

def midpointRecords (e : Fin m) : List (Event n m) :=
  [(Fin.castAdd m e,true,l3a_origIdx (x.tail e)),
    (Fin.natAdd m e,true,l3a_origIdx (x.head e))]

def incident (u : Fin (n+m)) : List (Event n m) :=
  match finSumFinEquiv.symm u with
  | .inl v => (x.inc v).flatMap (origRecord x v)
  | .inr e => midpointRecords x e

def active {n m : Nat} (mark : Fin (n+m)→Bool) (es : List (Event n m)) : List (Event n m) :=
  es.filter (fun e => !mark e.2.2)

def crossings (mark : Fin (n+m)→Bool) (us : List (Fin (n+m))) : List (Event n m) :=
  active mark (us.flatMap (incident x))

def halfValue (e : Fin (m+m)) : ℚ :=
  match finSumFinEquiv.symm e with
  | .inl e => x.flow e
  | .inr e => x.slack e

private theorem symm_addNat (e : Fin m) :
    finSumFinEquiv.symm (e.addNat m) = Sum.inr e := by
  rw [show e.addNat m = Fin.natAdd m e from Fin.ext (by simp [Nat.add_comm]),
    finSumFinEquiv_symm_apply_natAdd]

def mass (es : List (Event n m)) : ℚ := (es.map (fun e => halfValue x e.1)).sum

private theorem optional_add (b : Bool) (w a : ℚ) (has : Bool) :
    RatPost (l3a_cond b (do let z ← l3a_add w a; pure (z,true)) (w,has))
      (fun s => s.1 = w + if b then a else 0) := by
  cases b
  · exact RatPost.pure (by simp)
  · refine RatPost.atValue (p := l3a_add w a) (w+a) rfl ?_
    exact RatPost.pure rfl

/-- The mass of a single incidence's surviving ordered half-edges
equals exactly the two conditional increments used by the scan. -/
theorem orig_mass (mark : Fin (n+m)→Bool) (v : Fin n) (e : Fin m) :
    mass x (active mark (origRecord x v e)) =
      (if decide (x.tail e=v) && !mark (l3a_midIdx e) then x.flow e else 0) +
      (if decide (x.head e=v) && !mark (l3a_midIdx e) then x.slack e else 0) := by
  by_cases ht : x.tail e=v <;> by_cases hh : x.head e=v <;>
    cases hm : mark (l3a_midIdx e) <;>
    simp [mass,active,origRecord,halfValue,ht,hh,hm,finSumFinEquiv_symm_apply_castAdd,symm_addNat]

theorem mid_mass (mark : Fin (n+m)→Bool) (e : Fin m) :
    mass x (active mark (midpointRecords x e)) =
      (if !mark (l3a_origIdx (x.tail e)) then x.flow e else 0) +
      (if !mark (l3a_origIdx (x.head e)) then x.slack e else 0) := by
  cases ht : mark (l3a_origIdx (x.tail e)) <;> cases hh : mark (l3a_origIdx (x.head e)) <;>
    simp [mass,active,midpointRecords,halfValue,ht,hh,finSumFinEquiv_symm_apply_castAdd,symm_addNat]

theorem incidence_width (cap : Fin m→ℚ) (mark : Fin (n+m)→Bool) (v : Fin n)
    (w a : ℚ) (b : Bool) (es : List (Fin m)) :
    RatPost (Build.widthInc x cap mark v w a b es) (fun z =>
      z.1 = w + mass x (active mark (es.flatMap (origRecord x v)))) := by
  induction es generalizing w a b with
  | nil => exact RatPost.pure (by simp [mass,active])
  | cons e es ih =>
    rw [Build.widthInc]
    apply RatPost.next
    intro num
    refine (optional_add (decide (x.tail e=v) && !mark (l3a_midIdx e)) w (x.flow e) b).bind ?_
    intro t ht
    refine (optional_add (decide (x.head e=v) && !mark (l3a_midIdx e)) t.1 (x.slack e) t.2).bind ?_
    intro u hu
    refine (ih u.1 num u.2).mono ?_
    intro z hz
    rw [hz,hu,ht,List.flatMap_cons]
    have he : mass x (active mark (origRecord x v e ++ es.flatMap (origRecord x v))) =
        mass x (active mark (origRecord x v e)) + mass x (active mark (es.flatMap (origRecord x v))) := by
      simp [mass,active,List.filter_append,List.map_append,List.sum_append]
    rw [he,orig_mass]
    ring

theorem scan_width (bal : Fin n→ℚ) (cap : Fin m→ℚ) (mark : Fin (n+m)→Bool)
    (w a : ℚ) (b : Bool) (us : List (Fin (n+m))) :
    RatPost (Build.width x bal cap mark w a b us)
      (fun z => z.1 = w + mass x (crossings x mark us)) := by
  induction us generalizing w a b with
  | nil => exact RatPost.pure (by simp [crossings,mass,active])
  | cons u us ih =>
    have he : mass x (crossings x mark (u::us)) =
        mass x (active mark (incident x u)) + mass x (crossings x mark us) := by
      simp [mass,crossings,active,List.flatMap_cons,List.filter_append,List.map_append,List.sum_append]
    cases hu : finSumFinEquiv.symm u with
    | inl v =>
      rw [Build.width,hu]
      apply RatPost.next
      intro num
      refine (incidence_width x cap mark v w num b (x.inc v)).bind ?_
      intro z hz
      refine (ih z.1 z.2.1 z.2.2).mono ?_
      intro t ht
      rw [ht,hz,he,incident,hu]
      ring
    | inr e =>
      rw [Build.width,hu]
      apply RatPost.next
      intro num
      refine (optional_add (!mark (l3a_origIdx (x.tail e))) w (x.flow e) b).bind ?_
      intro z hz
      refine (optional_add (!mark (l3a_origIdx (x.head e))) z.1 (x.slack e) z.2).bind ?_
      intro t ht
      refine (ih t.1 num t.2).mono ?_
      intro s hs
      rw [hs,ht,hz,he,incident,hu,mid_mass]
      ring

end BlockFlow.Impl.BuildWords.CutEvents
