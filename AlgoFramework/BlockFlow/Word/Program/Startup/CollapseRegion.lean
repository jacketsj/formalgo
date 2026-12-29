import Engine.Library.NaturalIncidenceEndpoint
import Engine.RetainedFold
import Engine.PlanAllocation
import Engine.Coordinates
import MachineKit.VerifiedMoving
import MachineKit.VerifiedRegionWork

/-! # Compiled `O(n + m + 1)` connected-component collapse region (`collapseRun`) -/

set_option autoImplicit false
set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.StartupImpl.Collapse

open Engine Engine.Library MachineKit.Control Formalgo Formalgo.Lib.IR

abbrev GraphIn := ℕ × ℕ × List (ℕ × ℕ)

def uOf (g : GraphIn) (e : ℕ) : ℕ :=
  min (g.1 - 1) (Coordinates.read g.2.2 e).1

def vOf (g : GraphIn) (e : ℕ) : ℕ :=
  min (g.1 - 1) (Coordinates.read g.2.2 e).2

def halfSrc (g : GraphIn) (i : ℕ) : ℕ :=
  if i % 2 = 0 then uOf g (i / 2) else vOf g (i / 2)

def halfDst (g : GraphIn) (i : ℕ) : ℕ :=
  if i % 2 = 0 then vOf g (i / 2) else uOf g (i / 2)

/-! ### Phase 1: build undirected adjacency linked lists `(head, next, dest)` -/

abbrev AdjState := List ℕ × List ℕ × List ℕ

def linkStep (g : GraphIn) (s : AdjState) (i : ℕ) : AdjState :=
  let u := halfSrc g i
  let w := halfDst g i
  let prev := Coordinates.read s.1 u
  (s.1.set u (i + 1), s.2.1.set i prev, s.2.2.set i w)

def buildAdj (g : GraphIn) : AdjState :=
  (List.range (2 * g.2.1)).foldl (linkStep g)
    (List.replicate g.1 0, List.replicate (2 * g.2.1) 0, List.replicate (2 * g.2.1) 0)

def buildAdjPlan : Algorithm (fun g : GraphIn => (g, buildAdj g)) :=
  let alloc :=
    ((Algorithm.appendRowsNat (fun g : GraphIn => g.1) (fun _ => 0)).thenDo
      (Algorithm.appendRowsNat (fun z : GraphIn × List ℕ => 2 * z.1.2.1) (fun _ => 0))).thenDo
      (Algorithm.appendRowsNat (fun z : (GraphIn × List ℕ) × List ℕ => 2 * z.1.1.2.1) (fun _ => 0))
  alloc.thenDo ((Algorithm.rangeFoldKeeping linkStep).prepare
    (fun z : ((GraphIn × List ℕ) × List ℕ) × List ℕ =>
      (2 * z.1.1.1.2.1, z.1.1.1, (z.1.1.2, z.1.2, z.2))))

/-! ### Phase 2: single-loop DFS in `2 * n + 2 * m` ticks -/

abbrev DfsEnv := GraphIn × AdjState
abbrev DfsState := List ℕ × List ℕ × List ℕ × ℕ × ℕ

def dfsStep (env : DfsEnv) (s : DfsState) (_ : ℕ) : DfsState :=
  let n := env.1.1
  let head := env.2.1
  let next := env.2.2.1
  let dest := env.2.2.2
  let vis := s.1
  let root := s.2.1
  let stk := s.2.2.1
  let top := s.2.2.2.1
  let nextU := s.2.2.2.2
  if 0 < top then
    let p := Coordinates.read stk (top - 1)
    if p = 0 then
      (vis, root, stk, top - 1, nextU)
    else
      let i := p - 1
      let stk1 := stk.set (top - 1) (Coordinates.read next i)
      let w := Coordinates.read dest i
      if Coordinates.read vis w = 0 then
        (vis.set w 1, root, stk1.set top (Coordinates.read head w), top + 1, nextU)
      else
        (vis, root, stk1, top, nextU)
  else if nextU < n then
    let u := nextU
    if Coordinates.read vis u = 0 then
      (vis.set u 1, root.set u 1, stk.set 0 (Coordinates.read head u), 1, nextU + 1)
    else
      (vis, root, stk, 0, nextU + 1)
  else
    (vis, root, stk, 0, nextU)

def runDfs (env : DfsEnv) : DfsState :=
  (List.range (2 * env.1.1 + 2 * env.1.2.1)).foldl (dfsStep env)
    (List.replicate env.1.1 0, List.replicate env.1.1 0, List.replicate (env.1.1 + 1) 0, 0, 0)

def dfsPlan : Algorithm (fun env : DfsEnv => (env, runDfs env)) :=
  let alloc :=
    ((Algorithm.appendRowsNat (fun env : DfsEnv => env.1.1) (fun _ => 0)).thenDo
      (Algorithm.appendRowsNat (fun z : DfsEnv × List ℕ => z.1.1.1) (fun _ => 0))).thenDo
      (Algorithm.appendRowsNat (fun z : (DfsEnv × List ℕ) × List ℕ => z.1.1.1.1 + 1) (fun _ => 0))
  alloc.thenDo ((Algorithm.rangeFoldKeeping dfsStep).prepare
    (fun z : ((DfsEnv × List ℕ) × List ℕ) × List ℕ =>
      (2 * z.1.1.1.1.1 + 2 * z.1.1.1.1.2.1, z.1.1.1, (z.1.1.2, z.1.2, z.2, 0, 0))))

/-! ### Phase 3: assign component labels in `n` steps (handles `n = 0 ∨ m = 0` uniformly) -/

abbrev LabelEnv := ℕ × ℕ × List ℕ
abbrev LabelState := ℕ × List ℕ

def labelStep (env : LabelEnv) (s : LabelState) (u : ℕ) : LabelState :=
  if 1 ≤ env.1 ∧ 1 ≤ env.2.1 then
    if Coordinates.read env.2.2 u = 0 then
      (s.1 + 1, s.2.set u s.1)
    else
      s
  else
    (env.1, s.2.set u u)

def runLabels (env : LabelEnv) : ℕ × List ℕ :=
  let initK := if 1 ≤ env.1 ∧ 1 ≤ env.2.1 then 1 else env.1
  (List.range env.1).foldl (labelStep env) (initK, List.replicate env.1 0)

def labelPlan : Algorithm (fun env : LabelEnv => runLabels env) :=
  ((Algorithm.appendRowsNat (fun env : LabelEnv => env.1) (fun _ => 0)).thenDo
    ((Algorithm.rangeFoldKeeping labelStep).prepare
      (fun z : LabelEnv × List ℕ =>
        let initK := if 1 ≤ z.1.1 ∧ 1 ≤ z.1.2.1 then 1 else z.1.1
        (z.1.1, z.1, (initK, z.2))))).map Prod.snd

/-! ### Complete compiled region -/

def collapseRun (g : GraphIn) : ℕ × List ℕ :=
  let env : DfsEnv := (g, buildAdj g)
  let st := runDfs env
  runLabels (g.1, g.2.1, st.2.1)

def collapsePlan : Algorithm collapseRun :=
  ((buildAdjPlan.thenDo dfsPlan).map fun z : DfsEnv × DfsState =>
    (z.1.1.1, z.1.1.2.1, z.2.2.1)).thenDo labelPlan

def collapseFee (g : GraphIn) : ℕ :=
  16 * g.1 + 16 * g.2.1 + 40

theorem collapsePlan_cost (g : GraphIn) : collapsePlan.cost g ≤ collapseFee g := by
  change (g.1 + 1 + (2 * g.2.1 + 1) + (2 * g.2.1 + 1) + (1 + (2 * (2 * g.2.1) + 3 + 1)) +
    (g.1 + 1 + (g.1 + 1) + (g.1 + 1 + 1) + (1 + (2 * (2 * g.1 + 2 * g.2.1) + 3 + 1))) + 1) +
    ((g.1 + 1 + (1 + (2 * g.1 + 3 + 1))) + 1) ≤ 16 * g.1 + 16 * g.2.1 + 40
  omega

private local instance : Growth collapseFee := by
  unfold collapseFee; infer_instance

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 2000000 in
noncomputable def collapseCode := compile_moving_region(collapsePlan.kernel)

noncomputable def collapseRegion : VerifiedRegion collapseRun :=
  VerifiedRegion.ofBound collapsePlan collapseCode collapseFee collapsePlan_cost

theorem collapseRegion_cost (g : GraphIn) :
    collapseRegion.plan.cost g ≤ 40 * (g.1 + g.2.1 + g.2.2.length + 1) := by
  rw [collapseRegion, VerifiedRegion.ofBound_cost]
  unfold collapseFee
  omega

end BlockFlow.Word.Program.StartupImpl.Collapse
