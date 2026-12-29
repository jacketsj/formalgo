import Engine.Library.HeapWordsDown

/-! The bounded reconstruction pass implements the same
leftist merge result. Each saved frame creates exactly one
new persistent node. The arena contains enough unused rows
for all such writes, preserving every old reference. -/

namespace Engine.Library.HeapWords

open Engine Engine.Heap Priority.Leftist

structure UpInv (x : Input) (orig : Logical) (i : Nat) (z : Up) : Prop where
  room : z.2.1.1+z.2.2.2 ≤ (arena x).1+depth x
  arenaLength : z.2.1.2.length = (arena x).2.length
  frameLength : z.2.2.1.length = (frames x).length
  count : z.2.2.2 ≤ depth x-i
  represented : ∃ b : H, ∃ fs : List LogicalFrame,
    Engine.Heap.Output (rootView z) b ∧ List.Forall₂ (FrameRep (rootView z).2) (upFrames z) fs ∧
    foldFrames b fs = merged orig
  prior : rows (arena x) <+: rows z.2.1

-- Sketch: Terminal descent supplies the base result of
-- the abstract merge and its exact saved frames. All arena
-- rows are unchanged and the pending frames fit the budget.
theorem up_start {x : Input} {orig : Logical} {z : Down} (h : DownInv x orig (depth x) z)
    (hd : stop z.1) (hframe : depth x ≤ (frames x).length) : UpInv x orig 0 (base z) := by
  obtain ⟨a,fs,ha,hv₁,hv₂,hfs,hb,hfold,_hcmp⟩ := h.represented
  let law := merge_represents key
  let spec := abstractMerge_solves key
  have hm : (abstractMerge key).done a := (law.test _ _ ha).mp hd
  obtain ⟨hbase,hstack⟩ := base_eq z
  have hr := law.base _ _ ha hm
  have hval := spec.base_eq a ⟨hv₁,hv₂⟩ hm
  change merged a = (abstractMerge key).base a at hval
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change (arena z.1).1+z.2 ≤ _
    rw [h.arena_eq]
    have := h.bound
    omega
  · exact congrArg (fun a : Arena => a.2.length) h.arena_eq
  · exact h.frameLength
  · simpa [base] using h.bound
  · refine ⟨merged a,fs,?_,?_,hfold⟩
    · rw [hbase,hval]
      exact hr
    · rw [hstack,hbase]
      exact hfs.imp (fun g f hgf => law.baseFrame _ _ ha hm g f hgf)
  · change rows (arena x) <+: rows (arena z.1)
    rw [h.arena_eq]

-- Sketch: A nonempty frame stack allocates one arena row
-- and consumes one pending frame. Their sum stays bounded;
-- the generic concrete merge's representation law gives the
-- same reconstructed heap and preserves remaining frame refs.
theorem up_step {x : Input} {orig : Logical} {i : Nat} {z : Up} (h : UpInv x orig i z)
    (hcap : (arena x).1+depth x ≤ (arena x).2.length) (hframe : depth x ≤ (frames x).length) :
    UpInv x orig (i+1) (upStep z i) := by
  by_cases hz : z.2.2.2 = 0
  · rw [show upStep z i = z by simp [upStep,hz]]
    exact ⟨h.room,h.arenaLength,h.frameLength,by simp [hz],h.represented,h.prior⟩
  · obtain ⟨b,fs,hb,hfs,hfold⟩ := h.represented
    have hf : z.2.2.2 ≤ z.2.2.1.length := by rw [h.frameLength]; have := h.count; omega
    have hr : z.2.1.1 < z.2.1.2.length := by rw [h.arenaLength]; have := h.room; omega
    obtain ⟨he,hstack,hcursor,hlen,hframes,hcount⟩ := up_eq z i (by omega) hf hr
    have hstackpos : (upFrames z).length = z.2.2.2 := by simp [upFrames,Nat.min_eq_left hf]
    have hn : upFrames z ≠ [] := by intro he; rw [he] at hstackpos; simp at hstackpos; omega
    let law := merge_represents key
    cases hactual : upFrames z with
    | nil => exact False.elim (hn hactual)
    | cons f fs =>
      rw [hactual] at hfs
      cases hfs with
      | @cons _ g _ gs hfg htail =>
        have hhead : (upFrames z).headD default = f := by rw [hactual]; rfl
        have htail' : (upFrames z).tail = fs := by rw [hactual]; rfl
        let b' := assemble g.1 g.2 b
        have hb' := law.combine _ _ _ _ hb (by exact hfg)
        have htailRep := htail.imp (fun f' g' hfg' => law.unwindFrame _ _ _ _ hb hfg _ _ hfg')
        rw [hhead] at he
        rw [htail'] at hstack
        refine ⟨?_,hlen.trans h.arenaLength,?_,?_,?_,?_⟩
        · rw [hcursor,hcount]; have := h.room; omega
        · rw [hframes,h.frameLength]
        · rw [hcount]; have := h.count; omega
        · refine ⟨b',gs,?_,?_,?_⟩
          · rw [he]; exact hb'
          · rw [he,hstack]; exact htailRep
          · exact hfold
        · have hrows : rows (upStep z i).2.1 = (combine f (rootView z)).2 := congrArg Prod.snd he
          rw [hrows]
          unfold combine Engine.Heap.allocate
          dsimp only
          split <;> exact h.prior.trans (List.prefix_append _ _)

-- Sketch: Each reconstruction removes one occupied frame.
-- Once the fixed depth is spent, no frame remains and the
-- logical result is exactly the original leftist merge.
theorem merge_exact (x : Input) {orig : Logical} (h : Engine.Heap.Input (pairView (x,0)) orig)
    (ha : Valid key orig.1) (hb : Valid key orig.2) (hdepth : ranks orig ≤ depth x)
    (hframe : depth x ≤ (frames x).length) (hcap : (arena x).1+depth x ≤ (arena x).2.length) :
    Engine.Heap.Output ((output x).1,rows (output x).2.1) (merged orig) ∧
      rows (arena x) <+: rows (output x).2.1 ∧
      (output x).2.1.1 ≤ (arena x).1+depth x ∧ (output x).2.1.2.length = (arena x).2.length ∧
      (output x).2.2.length = (frames x).length := by
  obtain ⟨hd,hstop⟩ := descended_ready x h ha hb hdepth hframe
  let z := descended x
  have hall (i : Nat) : UpInv x orig i ((List.range i).foldl upStep (base z)) := by
    induction i with
    | zero => exact up_start hd hstop hframe
    | succ i ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      exact up_step ih hcap hframe
  have hd' : depth z.1 = depth x := hd.depth_eq
  have hf : UpInv x orig (depth x) (unwound z) := by
    unfold unwound
    rw [hd']
    exact hall _
  have hzero : (unwound z).2.2.2 = 0 := by have := hf.count; omega
  obtain ⟨b,fs,hb,hfs,hfold⟩ := hf.represented
  have hz : upFrames (unwound z) = [] := by simp [upFrames,hzero]
  rw [hz] at hfs
  cases hfs
  have he : b = merged orig := hfold
  refine ⟨he ▸ hb,hf.prior,?_,hf.arenaLength,hf.frameLength⟩
  change (unwound z).2.1.1 ≤ _
  have := hf.room
  omega

end Engine.Library.HeapWords
