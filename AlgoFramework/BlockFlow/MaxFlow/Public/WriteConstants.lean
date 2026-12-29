import MachineKit.VerifiedMoving
import MachineKit.VerifiedRegionWork
import MachineKit.Allocate
import MachineKit.Focus
import MachineKit.Inline

/-! Install the fixed program table and scalar setting. These are
construction-time constants, independent of the graph and tape.
Use the compiler's typed literal, allocation and indexed write
constructors. Each table cell is initialized by an actual write. -/
namespace BlockFlow.MaxFlow.Public.Write
open Engine MachineKit.Control

/-- A single fixed natural literal. The static compiler limit is
allowed to contain this construction-time value. -/
noncomputable def scalarRegion (v : Nat) : VerifiedRegion (fun _ : Nat=>v) :=
  VerifiedRegion.action _ (Mobile.lift (((constant Nat v v (by omega)).terms.assign (fun _=>rfl)).toPass))

noncomputable def zerosRegion (n : Nat) : VerifiedRegion (fun _ : Nat=>List.replicate n 0) := by
  let p := Algorithm.appendRowsNat (fun _ : Nat=>n) (fun _=>0)
  let c : Compiled p.kernel n := Compiled.allocate
    (constant Nat n n (by omega)) (constant Nat n 0 (by omega)) (by change 0≤n; omega)
  let r : VerifiedRegion (fun x : Nat=>(x,List.replicate n 0)) :=
    VerifiedRegion.ofBound p (Mobile.lift c.toPass) (fun _=>n+1) (fun _=>le_rfl)
  exact r.thenDo (verified_moving_action(fun z : Nat × List Nat=>z.2))

/-- One literal table write, with no run-time code generation. -/
noncomputable def putRegion (i v : Nat) : VerifiedRegion (fun xs : List Nat=>xs.set i v) := by
  let M := max i v
  let c : Compiled (Kernel.act (fun xs : List Nat=>xs.set i v)) M :=
    (Location.root (List Nat) M).write
      (constant (List Nat) M i (by unfold M; exact (le_max_left _ _).trans (Nat.le_succ _)))
      (constant (List Nat) M v (by unfold M; exact (le_max_right _ _).trans (Nat.le_succ _)))
  exact VerifiedRegion.action _ (Mobile.lift c.toPass)

def fill : Nat → List Nat → List Nat → List Nat
  | _, [], xs => xs
  | i, v::vs, xs => fill (i+1) vs (xs.set i v)

noncomputable def idRegion : VerifiedRegion (fun xs : List Nat=>xs) := verified_moving_action(fun xs : List Nat=>xs)

noncomputable def fillRegion (i : Nat) (vs : List Nat) : VerifiedRegion (fill i vs) :=
  match vs with
  | [] => idRegion
  | v::vs => (putRegion i v).thenDo (fillRegion (i+1) vs)

-- Sketch: Each compiled write pays one event, and the end marker
-- pays one primitive return.
theorem fill_cost (i : Nat) (vs xs : List Nat) :
    (fillRegion i vs).plan.cost xs=vs.length+1 := by
  induction vs generalizing i xs with
  | nil => rfl
  | cons v vs ih =>
    rw [fillRegion,VerifiedRegion.thenDo_cost,ih]
    change 1+(vs.length+1)=_
    simp
    omega

-- Sketch: Overwrite exactly the occupied prefix of the remaining
-- table. The unvisited tail is unchanged.
private theorem fill_append (left vs right : List Nat) (h : vs.length≤right.length) :
    fill left.length vs (left++right)=left++vs++right.drop vs.length := by
  induction vs generalizing left right with
  | nil => simp [fill]
  | cons v vs ih =>
    cases right with
    | nil => simp at h
    | cons w ws =>
      have hs : vs.length≤ws.length := by simpa using h
      rw [fill,List.set_append_right _ _ le_rfl,Nat.sub_self,List.set_cons_zero]
      change fill (left.length+1) vs (left++v::ws)=_
      have he := ih (left++[v]) ws hs
      simpa [List.append_assoc] using he

-- Sketch: The table has exactly its target length. Filling every
-- slot therefore returns the original constant list.
theorem fill_zeros (vs : List Nat) : fill 0 vs (List.replicate vs.length 0)=vs := by
  have h := fill_append [] vs (List.replicate vs.length 0) (by simp)
  simpa using h

noncomputable def tableRegion (vs : List Nat) : VerifiedRegion (fun _ : Nat=>vs) :=
  ((zerosRegion vs.length).thenDo (fillRegion 0 vs)).congr (fun _=>fill_zeros vs)

theorem scalar_cost (v x : Nat) : (scalarRegion v).plan.cost x=1 := rfl

theorem zeros_cost (n x : Nat) : (zerosRegion n).plan.cost x=n+2 := rfl

theorem table_cost (vs : List Nat) (x : Nat) : (tableRegion vs).plan.cost x=2*vs.length+3 := by
  rw [tableRegion,VerifiedRegion.congr_cost,VerifiedRegion.thenDo_cost,zeros_cost,fill_cost]
  omega

end BlockFlow.MaxFlow.Public.Write
