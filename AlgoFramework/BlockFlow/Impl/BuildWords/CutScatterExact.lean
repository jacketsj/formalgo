import BlockFlow.Impl.BuildWords.CutEvents
import BlockFlow.Impl.Build.Scatter

/-! The original second cut pass is the ordered fold of its oriented
crossing records. No sparsity or distinctness premise is imposed on
the original incidence and membership lists. -/

namespace BlockFlow.Impl.BuildWords.CutEvents
open Engine BlockFlow.Spec

variable {n m J L K : Nat} (x : IpmIn ℚ n m J L K)

def coefficient (w neg : ℚ) (e : Event n m) : ℚ :=
  halfValue x e.1 / (if e.2.1 then w else neg)

def coord (e : Fin (m+m)) : Fin (m+(m+J)) :=
  match finSumFinEquiv.symm e with
  | .inl e => l3a_cFlow e
  | .inr e => l3a_cSlack e

def block (e : Fin (m+m)) : Fin (m+(m+K)) :=
  match finSumFinEquiv.symm e with
  | .inl e => l3a_bFlow e
  | .inr e => l3a_bSlack e

def pushEvent (k : Fin L) (w neg : ℚ) (s : Build.Entries ℚ m J L K) (e : Event n m) :
    Build.Entries ℚ m J L K :=
  let a := coefficient x w neg e
  s.push (coord e.1) (l3a_pCut k) (block e.1) a |a|

private theorem condCross {A : Type} {a b : A} {p : Method (OpRet ℚ) A}
    (c : Bool) (h : RatPost p (fun z => z=b)) :
    RatPost (l3a_cond c p a) (fun z => z=if c then b else a) := by
  cases c
  · exact RatPost.pure rfl
  · exact h

private theorem flow_exact (k : Fin L) (d : ℚ) (s : Build.Entries ℚ m J L K) (e : Fin m) :
    RatPost (Build.crossFlow x k d s e)
      (fun z => z=s.push (l3a_cFlow e) (l3a_pCut k) (l3a_bFlow e) (x.flow e/d) |x.flow e/d|) := by
  unfold Build.crossFlow
  refine RatPost.atValue (p := l3a_div (x.flow e) d) (x.flow e/d) rfl ?_
  refine RatPost.atValue (p := l3a_abs (x.flow e/d)) |x.flow e/d| rfl ?_
  exact RatPost.pure rfl

private theorem slack_exact (k : Fin L) (d : ℚ) (s : Build.Entries ℚ m J L K) (e : Fin m) :
    RatPost (Build.crossSlack x k d s e)
      (fun z => z=s.push (l3a_cSlack e) (l3a_pCut k) (l3a_bSlack e) (x.slack e/d) |x.slack e/d|) := by
  unfold Build.crossSlack
  refine RatPost.atValue (p := l3a_div (x.slack e) d) (x.slack e/d) rfl ?_
  refine RatPost.atValue (p := l3a_abs (x.slack e/d)) |x.slack e/d| rfl ?_
  exact RatPost.pure rfl

private theorem flow_event (k : Fin L) (w neg : ℚ) (s : Build.Entries ℚ m J L K) (e : Fin m)
    (mid : Bool) (u : Fin (n+m)) :
    pushEvent x k w neg s (Fin.castAdd m e,mid,u) =
      s.push (l3a_cFlow e) (l3a_pCut k) (l3a_bFlow e) (x.flow e/(if mid then w else neg)) |x.flow e/(if mid then w else neg)| := by
  simp only [pushEvent,coefficient,halfValue,coord,block,finSumFinEquiv_symm_apply_castAdd]

private theorem slack_event (k : Fin L) (w neg : ℚ) (s : Build.Entries ℚ m J L K) (e : Fin m)
    (mid : Bool) (u : Fin (n+m)) :
    pushEvent x k w neg s (Fin.natAdd m e,mid,u) =
      s.push (l3a_cSlack e) (l3a_pCut k) (l3a_bSlack e) (x.slack e/(if mid then w else neg)) |x.slack e/(if mid then w else neg)| := by
  simp only [pushEvent,coefficient,halfValue,coord,block,finSumFinEquiv_symm_apply_natAdd]

theorem incidence_scatter (k : Fin L) (mark : Fin (n+m)→Bool) (w neg : ℚ) (v : Fin n)
    (s : Build.Entries ℚ m J L K) (es : List (Fin m)) :
    RatPost (Build.scatterInc x k mark neg v s es)
      (fun z => z=(active mark (es.flatMap (origRecord x v))).foldl (pushEvent x k w neg) s) := by
  induction es generalizing s with
  | nil => exact RatPost.pure rfl
  | cons e es ih =>
    rw [Build.scatterInc]
    refine (condCross _ (flow_exact x k neg s e)).bind ?_
    intro a ha
    refine (condCross _ (slack_exact x k neg a e)).bind ?_
    intro b hb
    refine (ih b).mono ?_
    intro z hz
    rw [hz,hb,ha,List.flatMap_cons]
    simp only [active,List.filter_append,List.foldl_append]
    congr 1
    by_cases ht : x.tail e=v <;> by_cases hh : x.head e=v <;>
      cases hm : mark (l3a_midIdx e) <;>
      simp only [origRecord,ht,hh,hm,decide_true,decide_false,Bool.not_false,Bool.not_true,
        Bool.and_true,Bool.and_false,if_true,if_false,
        Bool.false_eq_true,List.nil_append,List.append_nil,List.singleton_append,List.filter_nil,List.filter_cons,
        List.foldl_nil,List.foldl_cons,flow_event,slack_event]

theorem scan_scatter (k : Fin L) (mark : Fin (n+m)→Bool) (w neg : ℚ)
    (s : Build.Entries ℚ m J L K) (us : List (Fin (n+m))) :
    RatPost (Build.scatter x k mark w neg s us)
      (fun z => z=(crossings x mark us).foldl (pushEvent x k w neg) s) := by
  induction us generalizing s with
  | nil => exact RatPost.pure rfl
  | cons u us ih =>
    rw [Build.scatter]
    have he : crossings x mark (u::us) =
        active mark (incident x u) ++ crossings x mark us := by
      simp [crossings,active,List.flatMap_cons,List.filter_append]
    split
    · rename_i v hu
      refine (incidence_scatter x k mark w neg v s (x.inc v)).bind ?_
      intro a ha
      refine (ih a).mono ?_
      intro z hz
      rw [hz,ha,he,incident,hu,List.foldl_append]
    · rename_i e hu
      refine (condCross _ (flow_exact x k w s e)).bind ?_
      intro a ha
      refine (condCross _ (slack_exact x k w a e)).bind ?_
      intro b hb
      refine (ih b).mono ?_
      intro z hz
      rw [hz,hb,ha,he,incident,hu,List.foldl_append]
      congr 1
      cases ht : mark (l3a_origIdx (x.tail e)) <;> cases hh : mark (l3a_origIdx (x.head e)) <;>
        simp only [active,midpointRecords,ht,hh,Bool.not_true,Bool.not_false,
          Bool.false_eq_true,if_true,if_false,List.filter_cons,List.filter_nil,
          List.foldl_cons,List.foldl_nil,flow_event,slack_event]

end BlockFlow.Impl.BuildWords.CutEvents
