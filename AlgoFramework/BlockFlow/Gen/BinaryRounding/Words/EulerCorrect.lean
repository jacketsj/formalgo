import Engine.Library.EulerWords.Plan
import BlockFlow.Gen.ForestRoute.Words.Representation

/-! Exact primitive greedy Euler traversal. The shared original
oriented incidence CSR fixes the same row order as the source.
Every actual row cursor represents the source suffix, and the
natural mark code represents its optional orientation bit. -/

namespace BlockFlow.Gen.BinaryRounding.Words
open Engine Engine.Library Engine.Library.EulerWords
open BlockFlow.Gen.ForestRoute.Words

variable {n m : ℕ}

def orientCode : Option Bool → ℕ
  | none => 0
  | some true => 1
  | some false => 2

-- Sketch: The original direction bit is the low bit of its code.
theorem orientCode_arc (a : Euler.Arc m) :
    orientCode (some a.2)=ArcRowsWords.code a%2+1 := by
  rcases a with ⟨e,b⟩
  cases b <;> simp [orientCode,ArcRowsWords.code] <;> omega

/-- Exact mutable physical representation of the greedy state. -/
structure Rep (x : Euler.Input n m) (s : Euler.State n m) (z : EulerWords.State) : Prop where
  root_eq : root z=s.root
  current_eq : current z=s.current
  cursor_len : (cursors z).length=n
  mark_len : (marks z).length=m
  cursor_bound : ∀ v : Fin n, Coordinates.read (cursors z) v.val≤(Buckets.row x.rows v).length
  remaining : ∀ v : Fin n, Buckets.row s.remaining v =
    (Buckets.row x.rows v).drop (Coordinates.read (cursors z) v.val)
  mark_eq : ∀ e : Fin m, Coordinates.read (marks z) e.val=orientCode s.marks[e.val]

variable {x : Euler.Input n m} {s : Euler.State n m} {z : EulerWords.State}

-- Sketch: Both actual arrays are initialized to zero words,
-- representing untouched rows and absent edge orientations.
theorem start_rep (x : Euler.Input n m) : Rep x (Euler.start x) (EulerWords.start (source x)) := by
  refine ⟨rfl,rfl,by simp [EulerWords.start,cursors],by simp [EulerWords.start,marks],?_,?_,?_⟩
  · intro v
    simp [EulerWords.start,cursors,Coordinates.read,v.isLt]
  · intro v
    simp [EulerWords.start,cursors,Coordinates.read,v.isLt,Euler.start]
  · intro e
    simp [EulerWords.start,marks,Coordinates.read,e.isLt,Euler.start,orientCode]

-- Sketch: A nonempty source suffix witnesses a live packed
-- row cursor strictly below its original row length.
theorem Rep.cursor_lt (h : Rep x s z) (v : Fin n) (a : Euler.Arc m) (as : List (Euler.Arc m))
    (hr : Buckets.row s.remaining v=a::as) :
    Coordinates.read (cursors z) v.val < (Buckets.row x.rows v).length := by
  by_contra hn
  have he := h.remaining v
  rw [hr,List.drop_eq_nil_of_le (by omega)] at he
  contradiction

-- Sketch: A live raw cursor selects exactly the encoded first
-- direction of the represented suffix.
theorem Rep.cursor_head (h : Rep x s z) (v : Fin n) (a : Euler.Arc m) (as : List (Euler.Arc m))
    (hr : Buckets.row s.remaining v=a::as) :
    Segments.get (ForestWords.rows (source x)) v.val (Coordinates.read (cursors z) v.val)=ArcRowsWords.code a := by
  have hk := h.cursor_lt v a as hr
  rw [source_row_get x v _ hk]
  have he := h.remaining v
  rw [hr,List.drop_eq_getElem_cons hk,List.cons.injEq] at he
  rw [he.1]

-- Sketch: An empty dropped suffix forces its cursor to the
-- actual end of the immutable original row.
theorem Rep.cursor_empty (h : Rep x s z) (v : Fin n) (hr : Buckets.row s.remaining v=[]) :
    ¬Coordinates.read (cursors z) v.val < Segments.size (ForestWords.rows (source x)) v.val := by
  rw [source_row_size]
  have he := congrArg List.length (h.remaining v)
  rw [hr,List.length_nil,List.length_drop] at he
  omega

-- Sketch: The actual cursor increment removes precisely one
-- represented source head, retaining every other row and mark.
theorem Rep.pop (h : Rep x s z) (v : Fin n) (a : Euler.Arc m) (as : List (Euler.Arc m))
    (hr : Buckets.row s.remaining v=a::as) :
    Rep x (s.pop v as) (EulerWords.pop z v.val) := by
  have hk := h.cursor_lt v a as hr
  have he := h.remaining v
  rw [hr,List.drop_eq_getElem_cons hk,List.cons.injEq] at he
  refine ⟨h.root_eq,h.current_eq,by change ((cursors z).set v.val _).length=n; rw [List.length_set,h.cursor_len],
    h.mark_len,?_,?_,h.mark_eq⟩
  · intro u
    change Coordinates.vector n ((cursors z).set v.val (Coordinates.read (cursors z) v.val+1)) u≤_
    rw [Coordinates.vector_set h.cursor_len]
    by_cases hv : u=v
    · subst u
      simp only [if_true]
      omega
    · simp only [hv,if_false]
      exact h.cursor_bound u
  · intro u
    change Buckets.row (s.remaining.set v.val as) u=
      (Buckets.row x.rows u).drop (Coordinates.vector n
        ((cursors z).set v.val (Coordinates.read (cursors z) v.val+1)) u)
    rw [Coordinates.vector_set h.cursor_len]
    by_cases hv : u=v
    · subst u
      simpa [Buckets.row] using he.2
    · have hn : v.val≠u.val := fun h => hv (Fin.ext h.symm)
      simp only [Buckets.row,Vector.getElem_set,hn,if_false,hv]
      exact h.remaining u

-- Sketch: The physical parent-direction word marks precisely the
-- original edge and moves current to its opposite endpoint.
theorem Rep.mark (h : Rep x s z) (a : Euler.Arc m) :
    Rep x (s.mark x a) (EulerWords.mark (source x) z (ArcRowsWords.code a)) := by
  refine ⟨h.root_eq,source_head x a,h.cursor_len,by change ((marks z).set _ _).length=m; rw [List.length_set,h.mark_len],
    h.cursor_bound,h.remaining,?_⟩
  intro e
  change Coordinates.read ((marks z).set (ArcRowsWords.edgeId (ArcRowsWords.code a)) (ArcRowsWords.code a%2+1)) e.val=_
  rw [ArcRowsWords.code_edge,←orientCode_arc]
  change Coordinates.vector m ((marks z).set a.1.val (orientCode (some a.2))) e=_
  rw [Coordinates.vector_set h.mark_len]
  by_cases he : e=a.1
  · subst e
    simp [Euler.State.mark]
  · have hn : a.1.val≠e.val := fun hh => he (Fin.ext hh.symm)
    simp only [he,if_false,Euler.State.mark,Vector.getElem_set,hn]
    exact h.mark_eq e

-- Sketch: Exhausted current row advances both stored root indices.
theorem Rep.nextRoot (h : Rep x s z) : Rep x s.nextRoot (EulerWords.nextRoot z) :=
  ⟨by change root z+1=s.root+1; rw [h.root_eq],by change root z+1=s.root+1; rw [h.root_eq],
    h.cursor_len,h.mark_len,h.cursor_bound,h.remaining,h.mark_eq⟩

-- Sketch: Current-index, row exhaustion, enable and unused-mark
-- branches agree exactly with the represented source step.
theorem Rep.advance (h : Rep x s z) :
    Rep x (Euler.advance x s) (EulerWords.advance (source x) z) := by
  unfold Euler.advance EulerWords.advance
  by_cases hv : s.current < n
  · let v : Fin n := ⟨s.current,hv⟩
    have hv' : current z < ForestWords.vertices (source x) := by rw [h.current_eq,source_vertices]; exact hv
    rw [dif_pos hv,if_pos hv']
    change Rep x (match Buckets.row s.remaining v with
      | [] => s.nextRoot
      | a::rest => let t := s.pop v rest; if x.use a.1 && (s.marks[a.1.val]).isNone then t.mark x a else t) _
    rw [h.current_eq]
    cases hr : Buckets.row s.remaining v with
    | nil =>
      have hc := h.cursor_empty v hr
      change ¬Coordinates.read (cursors z) s.current < Segments.size (ForestWords.rows (source x)) s.current at hc
      rw [if_neg hc]
      exact h.nextRoot
    | cons a as =>
      have hc : Coordinates.read (cursors z) v.val < Segments.size (ForestWords.rows (source x)) v.val := by
        rw [source_row_size]
        exact h.cursor_lt v a as hr
      change Coordinates.read (cursors z) s.current < Segments.size (ForestWords.rows (source x)) s.current at hc
      rw [if_pos hc]
      have ha := h.cursor_head v a as hr
      change Segments.get (ForestWords.rows (source x)) s.current (Coordinates.read (cursors z) s.current)=_ at ha
      rw [ha]
      dsimp only []
      rw [source_enabled,ArcRowsWords.code_edge,h.mark_eq]
      have hp := h.pop v a as hr
      cases hb : x.use a.1 <;> cases hm : s.marks[a.1.val] <;>
        simp only [hb,hm,markCode,orientCode,Bool.false_and,Bool.true_and,Option.isNone_none,Option.isNone_some,
          if_false,if_true,false_and,true_and]
      · exact hp
      · rename_i b
        cases b <;> exact hp
      · exact hp.mark a
      · rename_i b
        cases b <;> exact hp
  · have hv' : ¬current z < ForestWords.vertices (source x) := by rwa [h.current_eq,source_vertices]
    rw [dif_neg hv,if_neg hv']
    exact h

/-- Every primitive bounded orientation prefix represents the
same greedy source prefix, with no parity premise. -/
-- Sketch: Both fixed iterations begin with their exact source
-- initial states and compose every exact local simulation.
theorem run_rep (x : Euler.Input n m) (k : ℕ) :
    Rep x (Euler.run x k) ((EulerWords.advance (source x))^[k] (EulerWords.start (source x))) := by
  induction k with
  | zero => exact start_rep x
  | succ k ih =>
    change Rep x ((Euler.advance x)^[k+1] (Euler.start x)) _
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.advance

/-- The physical mark array is the exact original greedy
orientation table, in original edge order. -/
-- Sketch: At the fixed public orientation budget use the final
-- pointwise mark correspondence and exact edge array length.
theorem orient_output (x : Euler.Input n m) :
    EulerWords.output (source x)=List.ofFn (fun e : Fin m => orientCode (Euler.orient x)[e.val]) := by
  have hk : EulerWords.ticks (source x)=Euler.tickBudget n m := rfl
  have h := run_rep x (Euler.tickBudget n m)
  unfold EulerWords.output EulerWords.run
  rw [hk]
  apply Coordinates.ext h.mark_len (by simp)
  funext e
  change Coordinates.read _ e.val=_
  rw [h.mark_eq]
  simp [Euler.orient,Coordinates.vector,Coordinates.read,e.isLt]

end BlockFlow.Gen.BinaryRounding.Words
