import BlockFlow.Impl.Shortcut.StoreWordsSplice
import BlockFlow.Impl.Shortcut.StoreWordsCleanup

/-! A physical pairing uses exactly the two logical cleaned
head records. Link cleanup and grid splicing preserve the
reference store and endpoint-notification order. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V] {k : Nat}

-- Sketch: The logical successful head lookup and physical
-- chain agree on the allocated handle, and the stored live
-- flag and original record follow from the slot relation.
theorem head_live {D : Nat} {idx : V ↪ Fin k} {s : Store} {t : ArcStore V} (h : Rep D idx s t)
    (ht : t.Valid) {dir : Bool} {v : V} {i : Nat} {a : Arc V} (ha : t.headRecord dir v = some (i,a)) :
    endpointHead s dir (idx v).val = i+1 ∧ (slot s (i+1)).1 = 1 ∧ ArcRep D idx (slot s (i+1)).2.1 a := by
  obtain ⟨hi,he,_⟩ := ArcStore.headRecord_spec ht ha
  have hc := (h.adj dir v).head_eq
  have hhead : (t.adj dir v).head? = some i := by
    unfold ArcStore.headRecord at ha
    cases hz : (t.adj dir v).head? with
    | none => simp [hz] at ha
    | some j =>
      rw [hz] at ha
      try dsimp only at ha
      cases hf : t.slots.get j with
      | none => simp [hf] at ha
      | some b => simp [hf] at ha; exact congrArg some ha.1
  rw [hhead] at hc
  exact ⟨hc,h.live hi he⟩

/-- Exact two cleaned physical heads and their splice. -/
structure PairWordsResult (D : Nat) (idx : V ↪ Fin k) (s : Store) (t : ArcStore V) (v : V) (r : ArcStore.PairResult V) where
  cleanIn : Store
  cleanOut : Store
  inSkips : Nat
  outSkips : Nat
  i : Nat
  j : Nat
  in_eq : cleanIn = (skip · true (idx v).val)^[inSkips] s
  out_eq : cleanOut = (skip · false (idx v).val)^[outSkips] cleanIn
  skipped_eq : inSkips+outSkips = r.skipped
  in_head : inHead cleanOut (idx v).val = i+1
  out_head : outHead cleanOut (idx v).val = j+1
  in_live : (slot cleanOut (i+1)).1 = 1
  out_live : (slot cleanOut (j+1)).1 = 1
  result_rep : Rep D idx (splice cleanOut (i+1) (j+1)) r.store
  touched_eq : [tail (slot cleanOut (i+1)).2.1,head (slot cleanOut (j+1)).2.1] = r.touched.map (fun w => (idx w).val)

-- Sketch: Trim each dead prefix in its prescribed order.
-- The successful source pair fixes the two surviving head
-- handles and its exact splice. Capacity is unchanged by
-- cleanup, so the two potential fresh writes fit.
theorem pair_words {D : Nat} (hD : 0 < D) {idx : V ↪ Fin k} {s : Store} {t : ArcStore V} (h : Rep D idx s t)
    (ht : t.Valid) (hv : ∀ a ∈ t.view, a.Valid) (v : V) {r : ArcStore.PairResult V}
    (hr : t.pairStep v = some r) (hcap : used s+2 ≤ (slots s).length) : Nonempty (PairWordsResult D idx s t v r) := by
  let t₁ := t.trimAdj true v
  let t₂ := t₁.trimAdj false v
  let p₁ := fun s => skip s true (idx v).val
  let p₂ := fun s => skip s false (idx v).val
  let s₁ := p₁^[t.skipped true v] s
  let s₂ := p₂^[t₁.skipped false v] s₁
  have hs₁ : Rep D idx s₁ t₁ := (cleanup_prefix h true v).1
  have hs₂ : Rep D idx s₂ t₂ := (cleanup_prefix hs₁ false v).1
  have ht₂ := ArcStore.valid_trimAdj (ArcStore.valid_trimAdj ht true v) false v
  have hlen (dir : Bool) (s : Store) (N : Nat) : (slots ((skip · dir (idx v).val)^[N] s)).length = (slots s).length := by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [Function.iterate_succ_apply',← ih]
      cases dir <;> rfl
  have hcap' : used s₂+2 ≤ (slots s₂).length := by
    change used (p₂^[t₁.skipped false v] s₁)+2 ≤ _
    have hu : used s₂ = used s := hs₂.cursor.trans h.cursor.symm
    rw [show used (p₂^[t₁.skipped false v] s₁) = used s from hu]
    rw [hlen,hlen]
    exact hcap
  change (match t₂.headRecord true v,t₂.headRecord false v with
    | some (i,a),some (j,b) => some ⟨t₂.spliceAt i j a b,t.skipped true v+t₁.skipped false v,[a.tail,b.head]⟩
    | _,_ => none) = some r at hr
  cases hi : t₂.headRecord true v with
  | none => simp [hi] at hr
  | some a =>
    obtain ⟨i,a⟩ := a
    cases hj : t₂.headRecord false v with
    | none => simp [hi,hj] at hr
    | some b =>
      obtain ⟨j,b⟩ := b
      simp only [hi,hj,Option.some.injEq] at hr
      subst r
      obtain ⟨hi',ha,hat⟩ := ArcStore.headRecord_spec ht₂ hi
      obtain ⟨hj',hb,hbt⟩ := ArcStore.headRecord_spec ht₂ hj
      have hne : j ≠ i := by
        intro he; subst j
        have hab := Option.some.inj (ha.symm.trans hb)
        subst b
        have hvalid := hv a ((t.slots.mem_view a).mpr ⟨i,hi',ha⟩)
        exact hvalid.2 (hbt.trans hat.symm)
      obtain ⟨hih,hif,hia⟩ := head_live hs₂ ht₂ hi
      obtain ⟨hjh,hjf,hja⟩ := head_live hs₂ ht₂ hj
      exact ⟨⟨s₁,s₂,t.skipped true v,t₁.skipped false v,i,j,rfl,rfl,rfl,hih,hjh,hif,hjf,
        splice_rep hD hs₂ hi' hj' hne ha hb hcap',by simp [hia.1,hja.2.1]⟩⟩

end BlockFlow.Impl.Shortcut.StoreWords
