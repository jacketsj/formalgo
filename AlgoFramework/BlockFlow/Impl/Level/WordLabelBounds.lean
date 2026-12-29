import BlockFlow.Impl.Level.WordControllerLive

/-! Every physical label is the accumulated little-endian split prefix.
Even for arbitrary node masks, neither prefix nor place value exceeds
the public binary tree depth. A leaf never writes a larger label. -/
namespace BlockFlow.Impl.Level.WordController
open Engine MachineKit.Control WordArena

def FrameBound (H C : Nat) (f : Frame) : Prop := depth f≤H ∧ label f≤C ∧ label f≤place f ∧ place f≤2^(H-depth f)
def LabelBound (H C : Nat) (s : State) : Prop := (∀ f∈stack s,FrameBound H C f) ∧ ∀ l∈labels s,l≤2^H ∧ l≤C

-- Sketch: The initial zero prefix and place one have exactly the
-- declared root depth. Unused stack slots and label cells are zero.
theorem initial_labels (x : Input) : LabelBound (H x) (cap x) (init x) := by
  constructor
  · intro f hf
    rcases List.mem_or_eq_of_mem_set hf with hh | rfl
    · have he : f=(default : Frame) := List.eq_of_mem_replicate hh
      subst f; change FrameBound (H x) (cap x) (0,0,0,0,0); simp [FrameBound,depth,label,place]
    · simp [FrameBound,root,depth,label,place]
  · intro v hv
    have he : v=0 := List.eq_of_mem_replicate hv
    rw [he]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩

-- Sketch: An out-of-bounds stack read defaults to zero. Every
-- occupied frame satisfies the same path-prefix bound.
theorem frame_bound {H C : Nat} {s : State} (h : LabelBound H C s) : FrameBound H C (frame s) := by
  unfold frame Coordinates.read
  cases he : (stack s)[sp s-1]? with
  | none => change FrameBound H C (0,0,0,0,0); simp [FrameBound,depth,label,place]
  | some f => exact h.1 f (List.mem_of_getElem? he)

-- Sketch: Doubling the little-endian place consumes one unit of
-- remaining depth. Adding the old place to the right prefix keeps
-- it at most the new place. The optional completed right task has
-- zero remaining depth and therefore the full label allowance.
theorem children_bound {H C : Nat} {f : Frame} (h : FrameBound H C f) (hd : 0<depth f)
    (x : Input) (hc : cap x=C) (k cont : Nat) : FrameBound H C (leftFrame x f k) ∧ FrameBound H C (rightFrame x f k cont) := by
  have hdep := h.1
  have hpow : 2*place f≤2^(H-(depth f-1)) := by
    have he : H-(depth f-1)=(H-depth f)+1 := by omega
    rw [he,pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_right _ h.2.2.2
  have hp : place f≤2*place f := by omega
  unfold FrameBound leftFrame rightFrame depth label place at *
  dsimp only at *
  rw [hc]
  refine ⟨⟨by omega,h.2.1,le_min h.2.1 (h.2.2.1.trans hp),(min_le_right ..).trans hpow⟩,?_⟩
  refine ⟨by split <;> omega,min_le_left ..,min_le_min le_rfl (by omega),?_⟩
  split
  · exact (min_le_right ..).trans hpow
  · have h' : H-(f.2.2.1-1)≤H-0 := by omega
    exact (min_le_right ..).trans (hpow.trans (Nat.pow_le_pow_right (by decide) h'))

-- Sketch: Leaf updates write only the current bounded prefix.
theorem leaf_bound {H C : Nat} {s : State} (h : LabelBound H C s) : LabelBound H C (leaf s) := by
  have hf := frame_bound h
  have hp : label (frame s)≤2^H := hf.2.2.1.trans (hf.2.2.2.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))
  refine ⟨h.1,?_⟩
  change ∀ v∈scatter (leafPrepare s).1,v≤2^H ∧ v≤C
  have aux (is : List Nat) (a : List Nat) (ha : ∀ v∈a,v≤2^H ∧ v≤C) : ∀ v∈is.foldl (scatterStep (leafPrepare s).1.1) a,v≤2^H ∧ v≤C := by
    induction is generalizing a with
    | nil => exact ha
    | cons i is ih =>
      rw [List.foldl_cons]
      apply ih
      intro v hv
      rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · exact ha _ hv
      · exact ⟨hp,hf.2.1⟩
  exact aux _ _ h.2

-- Sketch: The two replacement stack cells satisfy the child bound,
-- and every other frame and existing scattered label is unchanged.
theorem split_bound {H C : Nat} {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (hn : WordVisit.NodeLive node) (h : LabelBound H C s) (hc : cap (input s)=C) (hd : 0<depth (frame s)) :
    LabelBound H C (splitStage (visitStage node (readStage s))) := by
  let z := visitStage node (readStage s)
  let r := restore z
  have hcap : cap (input r)=C := by
    have he := (WordVisit.output_fields hn (visitPrepare (readStage s)).1).1
    exact (congrArg cap he).trans hc
  have hch := children_bound (frame_bound h) hd _ hcap (count (splitPrepare z).1.1) (splitPrepare z).2.2.2.2.2.2.2
  refine ⟨?_,h.2⟩
  intro f hf
  rcases List.mem_or_eq_of_mem_set hf with hf | rfl
  · rcases List.mem_or_eq_of_mem_set hf with hf | rfl
    · exact h.1 _ hf
    · exact hch.2
  · exact hch.1

-- Sketch: Both terminal branches preserve existing prefixes, while
-- an actual split uses a positive remaining depth.
theorem labels_step {H C : Nat} {s : State} {node : WordVisit.NodeInput → WordVisit.NodeOutput}
    (hn : WordVisit.NodeLive node) (h : LabelBound H C s) (hc : cap (input s)=C) : LabelBound H C (step node s) := by
  unfold step nonleaf afterVisit
  by_cases hl : simpleLeaf s
  · rw [if_pos hl]; exact leaf_bound h
  · rw [if_neg hl]
    split
    · exact leaf_bound h
    · have hd : 0<depth (frame s) := Nat.pos_of_ne_zero (fun he => hl (Or.inl he))
      exact split_bound hn h hc hd

-- Sketch: All controller transitions keep their original controls,
-- graph columns, and external tape exactly.
theorem erase_step {node : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive node) (s : State) :
    WordVisit.erase (input (step node s))=WordVisit.erase (input s) := by
  have h := (WordVisit.output_fields hn (visitPrepare (readStage s)).1).1
  unfold step nonleaf afterVisit
  split
  · rfl
  · split <;> exact h

-- Sketch: Induct over the bounded DFS countdown. The per-visit
-- prefix bound and original controls persist at each step.
theorem run_labels {node : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive node)
    (s : State) (k H C : Nat) (h : LabelBound H C s) (hc : cap (input s)=C) :
    LabelBound H C (Countdown.run flag (step node) k s) := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rw [Countdown.run]
    split
    · exact ih _ (labels_step hn h hc) ((congrArg cap (erase_step hn s)).trans hc)
    · exact h

-- Sketch: Initial zero labels and root frame satisfy the public
-- bound. The final vector is just the retained scatter output.
theorem output_labels {node : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive node) (x : Input) :
    ∀ v∈(output node x).2.1,v≤2^(H x) :=
  fun v hv => ((run_labels hn (init x) (fuel (init x)) (H x) (cap x) (initial_labels x) rfl).2 v hv).1

-- Sketch: The independent public natural cap also bounds every
-- scattered prefix, including malformed-mask paths.
theorem output_label_cap {node : WordVisit.NodeInput → WordVisit.NodeOutput} (hn : WordVisit.NodeLive node) (x : Input) :
    ∀ v∈(output node x).2.1,v≤cap x :=
  fun v hv => ((run_labels hn (init x) (fuel (init x)) (H x) (cap x) (initial_labels x) rfl).2 v hv).2

end BlockFlow.Impl.Level.WordController
