import BlockFlow.Impl.Shortcut.PruneWordsExact

/-! The entire physical greedy extraction pass agrees
with the logical newest-first terminal record view. Its
output prefix contains exactly one row per live record. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {n : Nat}

def pruneInput (D F : Nat) (target : Fin n → Nat) (s : Store) : ShortcutPruneWords.Input :=
  (n,D,F,List.ofFn target,s)

noncomputable def arcPrefix (t : ArcStore (TerminalVertex n)) (j : Nat) : List (Arc (Fin n)) :=
  (((List.range j).filterMap (fun i => t.slots.get (t.slots.next-1-i))).map projectArc)

-- Sketch: The descending handle sequence equals the
-- reverse occupied index range, hence the original view.
theorem arcPrefix_full (t : ArcStore (TerminalVertex n)) : arcPrefix t t.slots.next = t.view.map projectArc := by
  unfold arcPrefix ArcStore.view SlotTable.view
  have he : (List.range t.slots.next).map (fun i => t.slots.next-1-i) = (List.range t.slots.next).reverse := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [List.getElem_map,List.getElem_range,List.getElem_reverse,List.getElem_range]
      simp
  rw [← he,List.filterMap_map]
  rfl

-- Sketch: Each live slot contributes one arc to the logical
-- prefix and one pruned physical record. Dead slots skip
-- both observations. Apply the one-row refinement along
-- the exact newest-first traversal.
theorem prune_output_exact {D F : Nat} (hD : 0 < D) (hF : 0 < F) (target : Fin n → Nat)
    {s : Store} {t : ArcStore (TerminalVertex n)} (h : Rep D (BlockFlow.Impl.Shortcut.terminalIndex n) s t)
    (hterm : TerminalOnly t.view) :
    let x := pruneInput D F target s
    let z := (ShortcutPruneWords.output x).2
    let r (v : Fin n) := (target v : ℝ)/F
    List.Forall₂ (ArcRep (D*F) (Function.Embedding.refl (Fin n))) (z.2.2.take z.2.1)
      (greedyPrune r (t.view.map projectArc)) ∧
    z.2.1 = t.view.length ∧ z.2.2.length = used s := by
  let x := pruneInput D F target s
  let r (v : Fin n) := (target v : ℝ)/F
  let z (j : Nat) := (List.range j).foldl (ShortcutPruneWords.step x) (ShortcutPruneWords.seed x)
  have hseed : PruneRep (D*F) (z 0) r [] := by
    refine ⟨by simp [z,ShortcutPruneWords.seed,ShortcutPruneWords.vertices,x,pruneInput],?_,by simp [z,ShortcutPruneWords.seed],by simp [z,ShortcutPruneWords.seed]⟩
    funext v
    have hv := v.isLt
    have he : Coordinates.read (z 0).1 v.val = D*target v := by
      simp [z,ShortcutPruneWords.seed,ShortcutPruneWords.targetCell,ShortcutPruneWords.vertices,ShortcutPruneWords.rawGrid,
        ShortcutPruneWords.targets,Coordinates.read,x,pruneInput,hv]
    change ((Coordinates.read (z 0).1 v.val : Nat):ℝ)/(D*F:Nat) = _
    rw [he]
    unfold r
    push_cast
    field_simp
  have hscan (j : Nat) (hj : j ≤ used s) :
      PruneRep (D*F) (z j) ((arcPrefix t j).foldl greedyRemaining r) (greedyPrune r (arcPrefix t j)) ∧
      (z j).2.1 ≤ j ∧ (z j).2.2.length = used s := by
    induction j with
    | zero => exact ⟨hseed,Nat.le_refl _,by simp [z,ShortcutPruneWords.seed,ShortcutPruneWords.store,x,pruneInput]⟩
    | succ j ih =>
      obtain ⟨hp,hcount,hlen⟩ := ih (by omega)
      let i := used s-1-j
      have hi : i < used s := by unfold i; omega
      have hi' : i < t.slots.next := h.cursor ▸ hi
      have hhandle : used s-j=i+1 := by unfold i; omega
      have hstep : z (j+1) = ShortcutPruneWords.step x (z j) j := by unfold z; rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      have hprefix : arcPrefix t (j+1) = arcPrefix t j ++ ((t.slots.get i).toList.map projectArc) := by
        unfold arcPrefix
        rw [List.range_succ,List.filterMap_append,List.map_append]
        simp [h.cursor,i]
        cases he : t.slots.get (t.slots.next-1-j) <;> simp [List.filterMap_cons,he]
      rw [hstep,hprefix]
      cases he : t.slots.get i with
      | none =>
        have hr := h.dead hi' he
        have hz : ShortcutPruneWords.step x (z j) j = z j := by
          unfold ShortcutPruneWords.step
          change (if (slot s (used s-j)).1=1 then _ else _) = _
          rw [hhandle,hr,if_neg (by decide : ¬ (0:Nat)=1)]
        rw [hz]
        simpa using And.intro hp (And.intro (hcount.trans (Nat.le_succ _)) hlen)
      | some a =>
        obtain ⟨hr,ha⟩ := h.live hi' he
        have hmem : a ∈ t.view := (t.slots.mem_view a).mpr ⟨i,hi',he⟩
        obtain ⟨u,v,hu,hv⟩ := hterm a hmem
        have hcap : (z j).2.1 < (z j).2.2.length := by omega
        have hflag : (slot (ShortcutPruneWords.store x) (used (ShortcutPruneWords.store x)-j)).1 = 1 := by change (slot s (used s-j)).1=_; rw [hhandle]; exact hr
        have hrecord : ArcRep D (BlockFlow.Impl.Shortcut.terminalIndex n) (slot (ShortcutPruneWords.store x) (used (ShortcutPruneWords.store x)-j)).2.1 a := by change ArcRep D _ (slot s (used s-j)).2.1 a; rw [hhandle]; exact ha
        have hpr := prune_live_step (x := x) rfl hD hF hp hflag hrecord hu hv hcap
        have hnext : (ShortcutPruneWords.step x (z j) j).2.1 = (z j).2.1+1 ∧ (ShortcutPruneWords.step x (z j) j).2.2.length = (z j).2.2.length := by
          unfold ShortcutPruneWords.step
          rw [if_pos hflag]
          simp
        simp only [Option.toList_some,List.map_cons,List.map_nil,List.foldl_append,List.foldl_cons,List.foldl_nil,greedy_append,greedyPrune] at ⊢
        exact ⟨hpr,by rw [hnext.1]; omega,hnext.2.trans hlen⟩
  have hf := hscan (used s) le_rfl
  have hpref : arcPrefix t (used s) = t.view.map projectArc := by rw [h.cursor,arcPrefix_full]
  rw [hpref] at hf
  have hpr := hf.1.records
  have hlen := hpr.length_eq
  rw [List.length_take,Nat.min_eq_left hf.1.room] at hlen
  have hlen' (r : Fin n → ℝ) (xs : List (Arc (Fin n))) : (greedyPrune r xs).length = xs.length := by
    induction xs generalizing r with
    | nil => rfl
    | cons a as ih => simp [greedyPrune,ih]
  rw [hlen',List.length_map] at hlen
  exact ⟨hpr,hlen,hf.2.2⟩

end BlockFlow.Impl.Shortcut.StoreWords
