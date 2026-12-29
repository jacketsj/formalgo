import BlockFlow.Impl.Shortcut.ControlGlobalStep
import BlockFlow.Impl.Shortcut.ControlSeedRun

/-! The preallocated initial physical state has the empty
heap, all original vertices active, and zero cumulative
counts. Reverse seeding then executes the exact reference
`GlobalStore.start` batch and one phase change. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Priority Engine.Library.ShortcutControlWords Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {n : Nat}

-- Sketch: The initial physical active vector is one on
-- original indices and has no terminal-copy entries. This
-- is exactly the source activation function.
theorem seed_active (R P H : Nat) (s : Store) :
    activeRep (BlockFlow.Impl.Shortcut.terminalIndex n) (seed (n,R,P,H,s)) (GlobalStore.activate (TerminalVertex.originalList n)) := by
  intro v
  rw [GlobalStore.activate_eq]
  cases v with
  | inner v => simp [activeAt,seed,vertices,counts,seedVertices,active,BlockFlow.Impl.Shortcut.terminalIndex,Coordinates.read,v.isLt,TerminalVertex.originalList]
  | source v => simp [activeAt,seed,vertices,counts,seedVertices,active,BlockFlow.Impl.Shortcut.terminalIndex,TerminalVertex.originalList]
  | sink v =>
    have hv : ¬2*n+v.val<n := by omega
    simp [activeAt,seed,vertices,counts,seedVertices,active,BlockFlow.Impl.Shortcut.terminalIndex,TerminalVertex.originalList,hv]

-- Sketch: No node has been allocated, so the active heap
-- prefix is empty and its represented root address is zero.
theorem seed_heap (R P H : Nat) (s : Store) :
    heapRep (BlockFlow.Impl.Shortcut.terminalIndex n) (seed (n,R,P,H,s)) (Leftist.Heap.empty) := by
  refine ⟨⟨?_,Engine.Heap.Rep.empty _⟩,?_,?_⟩
  · exact Engine.BinaryStore.WellFormed.empty
  · simp [HeapWords.fits,seed]
  · simp [seed,mergeDepth]

-- Sketch: When all initial seeds are consumed, the next
-- microstep enters minimum selection, unless there are no
-- originals, in which case it already marks success.
theorem finish_seed (x : WordState) (hp : phase x=0) (hc : seedCursor x=vertices x) : reverseStep x=endPhase x := by
  simp [reverseStep,reversePushNeeded,needPop,plainStep,hp,hc,endPhase]

structure StartExec (D R P H : Nat) (s : Store) (es : List (Arc (TerminalVertex n))) (x : WordState) : Prop where
  represented : GlobalRep (BlockFlow.Impl.Shortcut.terminalIndex n) D x (GlobalStore.start (TerminalVertex.originalList n) es)
  vertices_eq : vertices x=n
  slots_eq : (slots (store x)).length=(slots s).length
  store_eq : store x=s
  buffer_eq : (touched x).length=2*P
  depth_eq : x.1.1=H
  heap_length : x.1.2.2.1.2.length=(2*H+1)*(n+2*P)
  heap_used : x.1.2.2.1.1≤(H+1)*n
  frame_length : x.1.2.2.2.length=H
  fuel_eq : fuel x=initialFuel (n,R,P,H,s)-(n+1)

-- Sketch: The reserved heap can hold all seed pushes,
-- including their entire fixed depth allowance. Use the
-- exact reverse seeding theorem with the full original
-- list, then perform the prescribed phase change.
theorem start_exec {D R P H : Nat} {s : Store} {es : List (Arc (TerminalVertex n))}
    (h : Rep D (BlockFlow.Impl.Shortcut.terminalIndex n) s (ArcStore.insertAll es ArcStore.empty))
    (hH : 2*Nat.clog 2 (n+2*P+1)+2≤H) :
    StartExec D R P H s es (reverseStep^[n+1] (seed (n,R,P,H,s))) := by
  let x := seed (n,R,P,H,s)
  let t := ArcStore.insertAll es ArcStore.empty
  let vs := TerminalVertex.originalList n
  let batch := (heapQ (TerminalVertex n)).pushAllMeasured (heapM (TerminalVertex n)).push (vs.map (fun v => (v,t.degrees v))) (heapQ (TerminalVertex n)).empty
  have hq := seed_heap (n := n) R P H s
  have ha := seed_active (n := n) R P H s
  have hlabels : seedLabels n n=vs := by unfold seedLabels vs; apply List.take_of_length_le; rw [TerminalVertex.originalList_length]
  have hroom : HeapWords.room x.1 ((x.1.1+1)*n) := by
    change 0+(H+1)*n ≤ (List.replicate ((2*H+1)*(n+2*P)) (default : HeapWords.Node)).length
    rw [List.length_replicate,zero_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₁ := seed_run_exec (x := x) (q := Leftist.Heap.empty) h rfl rfl hq (heapQ (TerminalVertex n)).empty_valid n (by change 0+n=n; omega) (n+2*P)
    (by change 0+n≤n+2*P; omega) hH hroom
  rw [hlabels] at h₁
  let y := reverseStep^[n] x
  have hy : SeedExec x y batch.1 n batch.2 := h₁
  have hcur : seedCursor y=vertices y := by rw [hy.cursor_eq,hy.vertices_eq]; change 0+n=n; omega
  let z := reverseStep y
  have hz : z=endPhase y := finish_seed y hy.phase_eq hcur
  have he : reverseStep^[n+1] x=z := Function.iterate_succ_apply' reverseStep n x
  have hs : store z=s := by rw [hz]; exact hy.store_eq
  have hv : vertices z=n := by rw [hz]; exact hy.vertices_eq
  have hqz : z.1=y.1 := by rw [hz]; rfl
  have hrep : GlobalRep (BlockFlow.Impl.Shortcut.terminalIndex n) D z (GlobalStore.start vs es) := by
    refine {
      represented := hs.symm ▸ h
      heap := by unfold heapRep; rw [hqz]; exact hy.heap
      active_cells := ?_
      active_length := ?_
      phase_eq := ?_
      flag_eq := ?_
      remaining_eq := ?_
      pair_eq := ?_
      skipped_eq := ?_
      push_eq := ?_
      pop_eq := ?_
      comparison_eq := ?_ }
    · intro v; unfold activeAt; rw [hz]
      change activeAt y _ ↔ GlobalStore.activate vs v=true
      unfold activeAt; rw [hy.active_eq,hy.vertices_eq]; exact ha v
    · rw [hz]; change (active y).length=vertices y; rw [hy.active_eq,hy.vertices_eq]; simp [x,seed,active,vertices,counts,seedVertices]
    · rw [hz]; rfl
    · rw [hz]; change (if remaining y=0 then 1 else 0) = (if vs.length=0 then 1 else 0); rw [hy.remaining_eq]; change (if n=0 then 1 else 0)=_; rw [TerminalVertex.originalList_length]
    · rw [hz]; change remaining y=vs.length; rw [hy.remaining_eq]; exact (TerminalVertex.originalList_length n).symm
    · rw [hz]; exact hy.pairs_eq
    · rw [hz]; exact hy.skipped_eq
    · rw [hz]; change pushes y=vs.length; rw [hy.pushes_eq]; change 0+n=vs.length; simp [vs,TerminalVertex.originalList_length]
    · rw [hz]; exact hy.pops_eq
    · rw [hz]; change comparisons y=batch.2; rw [hy.comparisons_eq]; change 0+batch.2=batch.2; omega
  rw [he]
  refine ⟨hrep,hv,by rw [hs],hs,?_,?_,?_,?_,?_,?_⟩
  · rw [hz]; change (touched y).length=_; rw [hy.touched_eq]; simp [x,seed,touched,pairCap]
  · rw [hqz,hy.depth_eq]; rfl
  · rw [hqz,hy.heapLength_eq]; simp [x,seed,heapCap,pushCap,mergeDepth,seedVertices,pairCap]
  · rw [hqz]; have hh := hy.heapUsed_le; change _≤0+(H+1)*n at hh; omega
  · rw [hqz,hy.frameLength_eq]; simp [x,seed,mergeDepth]
  · rw [hz]; change fuel y-1=_; rw [hy.fuel_eq]; change initialFuel (n,R,P,H,s)-n-1=_; rw [Nat.sub_sub]

end BlockFlow.Impl.Shortcut.StoreWords
