import BlockFlow.Impl.Level.WordStackFuel

/-! Mathematical task replay of the physical DFS controller. Each task
stores its represented local list, remaining depth and little-endian
label prefix. Expanding the task list by one visit is exactly one
unfolding of the recursive source traversal. -/
namespace BlockFlow.Impl.Level.WordController
open Engine WordArena
abbrev Task := List Nat × Nat × Nat × Nat
abbrev Data := Input × NaturalPackedParent.Scratch × List Nat
abbrev TaskState := Data × List Task

def observeTask (s : State) (f : Frame) : Task := (read (f,arena s),depth f,label f,place f)
def observe (s : State) : TaskState := ((input s,scratch s,labels s),(tasks s).reverse.map (observeTask s))
def writeLeaf (d : Data) (vs : List Nat) (q : Nat) : Data := (d.1,d.2.1,vs.foldl (fun a v => a.set v q) d.2.2)
def taskVisit (node : WordVisit.NodeInput → WordVisit.NodeOutput) (d : Data) (vs : List Nat) := WordVisit.output node (d.1,d.2.1,vs)
def taskData (d : Data) (z : WordVisit.Output) : Data := (z.1.1,z.1.2.1,d.2.2)
def child (vs mask : List Nat) (b : Bool) := ((List.range vs.length).filter (fun i => decide (Coordinates.read mask i≠0)=b)).map (Coordinates.read vs)
def children (d : Data) (t : Task) (mask : WordVisit.Mask) : Task × Task :=
  let q := t.2.2.1
  let p := t.2.2.2
  let c := cap d.1
  ((child t.1 mask.2.2 true,t.2.1-1,q,min c (2*p)),
    (child t.1 mask.2.2 false,if mask.2.1=1 then t.2.1-1 else 0,min c (q+p),min c (2*p)))

/-- Recursive left-first task evaluation on the actual compact reply.
This is the mathematical specification of the arena traversal. -/
def recursive (node : WordVisit.NodeInput → WordVisit.NodeOutput) : Nat → Data → List Nat → Nat → Nat → Data
  | 0,d,vs,q,_ => writeLeaf d vs q
  | fuel+1,d,vs,q,p =>
      if vs.isEmpty then writeLeaf d vs q else
      let z := taskVisit node d vs
      let d' := taskData d z
      if z.2.1≠1 then writeLeaf d' vs q else
      let kids := children d' (vs,fuel+1,q,p) z.2
      let a := recursive node fuel d' kids.1.1 kids.1.2.2.1 kids.1.2.2.2
      if z.2.2.1=1 then recursive node fuel a kids.2.1 kids.2.2.2.1 kids.2.2.2.2 else writeLeaf a kids.2.1 kids.2.2.2.1

def finishTasks (node : WordVisit.NodeInput → WordVisit.NodeOutput) : List Task → Data → Data
  | [],d => d
  | t::ts,d => finishTasks node ts (recursive node t.2.1 d t.1 t.2.2.1 t.2.2.2)

def expand (node : WordVisit.NodeInput → WordVisit.NodeOutput) (s : TaskState) : TaskState :=
  match s.2 with
  | [] => s
  | t::ts =>
    if t.2.1=0 ∨ t.1.isEmpty then (writeLeaf s.1 t.1 t.2.2.1,ts) else
    let z := taskVisit node s.1 t.1
    let d := taskData s.1 z
    if z.2.1≠1 then (writeLeaf d t.1 t.2.2.1,ts) else
    let kids := children d t z.2
    (d,kids.1::kids.2::ts)

def finishReplay (node : WordVisit.NodeInput → WordVisit.NodeOutput) (s : TaskState) := finishTasks node s.2 s.1

-- Sketch: Expanding the first task is either a completed leaf or
-- precisely the recursive left and right continuation.
theorem expand_eq (node : WordVisit.NodeInput → WordVisit.NodeOutput) (s : TaskState) : finishReplay node (expand node s)=finishReplay node s := by
  rcases s with ⟨d,ts⟩
  cases ts with
  | nil => rfl
  | cons t ts =>
    rcases t with ⟨vs,k,q,p⟩
    cases k with
    | zero => simp [expand,finishReplay,finishTasks,recursive]
    | succ k =>
      by_cases hv : vs.isEmpty
      · simp [expand,finishReplay,finishTasks,recursive,hv]
      · simp only [expand,reduceCtorEq,false_or,hv,if_false,finishReplay,finishTasks,recursive]
        split
        · rfl
        · dsimp only [children]
          split <;> rfl

-- Sketch: The stack prefix's current task becomes the first task
-- in the reversed mathematical worklist.
theorem observe_last {s : State} (hs : Safe s) (h0 : 0<sp s) :
    (observe s).2=observeTask s (frame s)::((tasks s).take (sp s-1)).reverse.map (observeTask s) := by
  have he := tasks_last s h0 hs.top
  unfold observe
  rw [he,List.reverse_append,List.reverse_singleton,List.singleton_append,List.map_cons]
  have hpre : ((stack s).take (sp s-1)++[frame s]).take (sp s-1)=(stack s).take (sp s-1) := by
    have hi : ((stack s).take (sp s-1)).length=sp s-1 := by have hh := hs.top; simp [List.length_take]; omega
    rw [← hi]; simp
  rw [hpre]

-- Sketch: Scattering indexed arena reads is exactly a fold over the
-- represented local vertex list in that same order.
theorem leaf_data (s : State) : (observe (leaf s)).1=writeLeaf (observe s).1 (observeTask s (frame s)).1 (observeTask s (frame s)).2.2.1 := by
  unfold observe observeTask writeLeaf leaf leafFinish scatter WordArena.read
  rw [List.foldl_map]
  rfl

theorem leaf_observe {s : State} (hs : Safe s) (h0 : 0<sp s) :
    observe (leaf s)=(writeLeaf (observe s).1 (observeTask s (frame s)).1 (observeTask s (frame s)).2.2.1,((tasks s).take (sp s-1)).reverse.map (observeTask s)) := by
  apply Prod.ext (leaf_data s)
  change ((stack s).take (sp s-1)).reverse.map (observeTask (leaf s))=_
  have he : observeTask (leaf s)=observeTask s := rfl
  rw [he]
  unfold tasks
  rw [List.take_take,min_eq_left (Nat.sub_le ..)]
end BlockFlow.Impl.Level.WordController
