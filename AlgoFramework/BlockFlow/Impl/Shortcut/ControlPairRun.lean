import BlockFlow.Impl.Shortcut.ControlTrimRun
import Engine.Library.HeapWordsArena
import Engine.Library.ShortcutControllerBounds

/-! One successful logical local pairing is implemented
by its exact dead-prefix microsteps and one splice. The
notification buffer receives the same two endpoint labels
in their original logical order. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Library.ShortcutControlWords Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {V : Type*} [DecidableEq V] {k : Nat}

def touchedPrefix (x : WordState) : List Nat := (touched x).take (notificationCount x)

-- Sketch: A live incoming and outgoing head and sufficient
-- reserved storage force the splice branch, which increments
-- the pairing count and writes exactly two notification rows.
theorem step_splice (x : WordState) (hp : phase x=2) (hd : 0 < degree (store x) (vertex x))
    (hi : inHead (store x) (vertex x) ≠ 0) (hl : (slot (store x) (inHead (store x) (vertex x))).1=1)
    (hj : outHead (store x) (vertex x) ≠ 0) (ho : (slot (store x) (outHead (store x) (vertex x))).1=1)
    (hcap : used (store x)+2 ≤ (slots (store x)).length) (ht : notificationCount x+2 ≤ (touched x).length) :
    reverseStep x =
      let i := inHead (store x) (vertex x)
      let j := outHead (store x) (vertex x)
      plain x 0 2 (vertex x) (remaining x) (notificationCount x+2) 0 (pairs x+1) (skipped x)
        (splice (store x) i j) (active x) (((touched x).set (notificationCount x) (tail (slot (store x) i).2.1)).set (notificationCount x+1) (head (slot (store x) j).2.1)) := by
  rw [local_step_eq x hp]
  unfold ShortcutControlWords.pairStep
  dsimp only
  rw [if_neg (Nat.ne_of_gt hd),if_neg hi,hl,if_neg (by decide : ¬ (1:Nat)=0),if_neg hj,ho,if_neg (by decide : ¬ (1:Nat)=0),if_pos ⟨hcap,ht⟩]

structure LocalExec (idx : V ↪ Fin k) (D : Nat) (x y : WordState) (t : ArcStore V)
    (N S : Nat) (notify : List V) : Prop where
  represented : Rep D idx (store y) t
  phase_eq : phase y = 2
  flag_eq : flag y = 0
  notification_zero : notificationCursor y = 0
  vertex_eq : vertex y = vertex x
  vertices_eq : vertices y = vertices x
  remaining_eq : remaining y = remaining x
  seed_eq : seedCursor y = seedCursor x
  queue_eq : y.1 = x.1
  active_eq : active y = active x
  pairs_eq : pairs y = pairs x+N
  skipped_eq : skipped y = skipped x+S
  pushes_eq : pushes y = pushes x
  pops_eq : pops y = pops x
  comparisons_eq : comparisons y = comparisons x
  notification_eq : notificationCount y = notificationCount x+notify.length
  touched_eq : touchedPrefix y = touchedPrefix x ++ notify.map (fun v => (idx v).val)
  buffer_eq : (touched y).length = (touched x).length
  arena_eq : (slots (store y)).length = (slots (store x)).length
  fuel_eq : fuel y = fuel x-(N+S)

-- Sketch: Following both immutable-link cleanups never
-- changes occupied slot count or array length. Induct on
-- the number of skipped heads.
theorem trim_shape (s : Store) (dir : Bool) (v j : Nat) :
    used ((skip · dir v)^[j] s) = used s ∧ (slots ((skip · dir v)^[j] s)).length = (slots s).length := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih => rw [Function.iterate_succ_apply']; cases dir <;> exact ih

-- Sketch: Both stale-prefix executions commute with their
-- logical trims. The two surviving head records determine
-- the exact splice and appended notifications, with the
-- original sparse state carried through the local frame.
theorem local_pair_exec {D : Nat} (hD : 0 < D) {idx : V ↪ Fin k} {x : WordState} {t : ArcStore V}
    (h : Rep D idx (store x) t) (ht : t.Valid) (hvalid : ∀ a ∈ t.view,a.Valid) {v : V}
    (hvertex : vertex x = (idx v).val) (hp : phase x=2) (hf : flag x=0) (hz : notificationCursor x=0)
    (hdeg : 0 < t.degrees v) {r : ArcStore.PairResult V} (hr : t.pairStep v=some r)
    (hcap : used (store x)+2 ≤ (slots (store x)).length) (hbuf : notificationCount x+2 ≤ (touched x).length) :
    LocalExec idx D x (reverseStep^[r.skipped+1] x) r.store 1 r.skipped r.touched := by
  let t₁ := t.trimAdj true v
  let t₂ := t₁.trimAdj false v
  let N := t.skipped true v
  let M := t₁.skipped false v
  let s₁ := (skipIn · (vertex x))^[N] (store x)
  let s₂ := (skipOut · (vertex x))^[M] s₁
  have hv₁ := ArcStore.valid_trimAdj ht true v
  have hv₂ := ArcStore.valid_trimAdj hv₁ false v
  have h₁ : Rep D idx s₁ t₁ := by
    have hc := (cleanup_prefix h true v).1
    change Rep D idx ((skipIn · (idx v).val)^[N] (store x)) t₁ at hc
    simpa only [← hvertex] using hc
  have h₂ : Rep D idx s₂ t₂ := by
    have hc := (cleanup_prefix h₁ false v).1
    change Rep D idx ((skipOut · (idx v).val)^[M] s₁) t₂ at hc
    simpa only [← hvertex] using hc
  have hdeg' : 0 < degree (store x) (vertex x) := by rw [hvertex,h.deg]; exact hdeg
  have hrun₁ : reverseStep^[N] x = localFrame x N s₁ := by
    apply trim_in_steps x N hp hf hz hdeg'
    intro j hj
    have hc := (cleanup_prefix h true v).2 j hj
    change 0 < inHead ((skipIn · (idx v).val)^[j] (store x)) (idx v).val ∧ _ at hc
    rw [← hvertex] at hc
    exact hc
  change (match t₂.headRecord true v,t₂.headRecord false v with
    | some (i,a),some (j,b) => some ⟨t₂.spliceAt i j a b,N+M,[a.tail,b.head]⟩
    | _,_ => none) = some r at hr
  cases he₁ : t₂.headRecord true v with
  | none => simp [he₁] at hr
  | some a =>
    obtain ⟨i,a⟩ := a
    cases he₂ : t₂.headRecord false v with
    | none => simp [he₁,he₂] at hr
    | some b =>
      obtain ⟨j,b⟩ := b
      simp only [he₁,he₂,Option.some.injEq] at hr
      subst r
      have hrec₁ : t₁.headRecord true v = some (i,a) := (ArcStore.headRecord_trim_other t₁ v (by decide : true ≠ false)).symm.trans he₁
      obtain ⟨hh₁,hl₁,_⟩ := head_live h₁ hv₁ hrec₁
      have hdeg₁ : 0 < degree s₁ (vertex x) := by rw [show degree s₁ (vertex x) = degree (store x) (vertex x) from iterate_skip_degree _ true _ _ _]; exact hdeg'
      have hhi₁ : inHead s₁ (vertex x) ≠ 0 := by rw [hvertex]; exact fun he => Nat.succ_ne_zero _ (hh₁.symm.trans he)
      have hhl₁ : (slot s₁ (inHead s₁ (vertex x))).1=1 := by rw [hvertex]; change (slot s₁ (endpointHead s₁ true (idx v).val)).1=1; rw [hh₁]; exact hl₁
      have hrun₂ : reverseStep^[M] (localFrame x N s₁) = localFrame (localFrame x N s₁) M s₂ := by
        apply trim_out_steps (localFrame x N s₁) M rfl rfl rfl hdeg₁ hhi₁ hhl₁
        intro a ha
        have hc := (cleanup_prefix h₁ false v).2 a ha
        change 0 < outHead ((skipOut · (idx v).val)^[a] s₁) (idx v).val ∧ _ at hc
        rw [← hvertex] at hc
        exact hc
      have hrun : reverseStep^[N+M] x = localFrame x (N+M) s₂ := by
        rw [Nat.add_comm N M,Function.iterate_add_apply,hrun₁,hrun₂,localFrame_add,Nat.add_comm M N]
      obtain ⟨hi,ha,hat⟩ := ArcStore.headRecord_spec hv₂ he₁
      obtain ⟨hj,hb,hbt⟩ := ArcStore.headRecord_spec hv₂ he₂
      have hne : j≠i := by
        intro he; subst j
        have hab := Option.some.inj (ha.symm.trans hb)
        subst b
        exact (hvalid a ((t.slots.mem_view a).mpr ⟨i,hi,ha⟩)).2 (hbt.trans hat.symm)
      obtain ⟨hih,hif,hia⟩ := head_live h₂ hv₂ he₁
      obtain ⟨hjh,hjf,hja⟩ := head_live h₂ hv₂ he₂
      have hshape₁ := trim_shape (store x) true (vertex x) N
      have hshape₂ := trim_shape s₁ false (vertex x) M
      change used s₁ = used (store x) ∧ (slots s₁).length = (slots (store x)).length at hshape₁
      change used s₂ = used s₁ ∧ (slots s₂).length = (slots s₁).length at hshape₂
      have hroom : used s₂+2 ≤ (slots s₂).length := by change used _+2 ≤ _; rw [hshape₂.1,hshape₂.2,hshape₁.1,hshape₁.2]; exact hcap
      have hdeg₂ : 0 < degree s₂ (vertex x) := by rw [show degree s₂ (vertex x)=degree s₁ (vertex x) from iterate_skip_degree _ false _ _ _]; exact hdeg₁
      let y := localFrame x (N+M) s₂
      have hii : inHead (store y) (vertex y) = i+1 := by change inHead s₂ (vertex x)=_; rw [hvertex]; exact hih
      have hjj : outHead (store y) (vertex y) = j+1 := by change outHead s₂ (vertex x)=_; rw [hvertex]; exact hjh
      have hstep := step_splice y rfl hdeg₂ (hii.trans_ne (Nat.succ_ne_zero _)) (by rw [hii]; exact hif) (hjj.trans_ne (Nat.succ_ne_zero _)) (by rw [hjj]; exact hjf) hroom hbuf
      change LocalExec idx D x (reverseStep^[N+M+1] x) (t₂.spliceAt i j a b) 1 (N+M) [a.tail,b.head]
      rw [Function.iterate_succ_apply',hrun]
      change LocalExec idx D x (reverseStep y) _ _ _ _
      rw [hstep,hii,hjj]
      dsimp only
      refine {
        represented := splice_rep hD h₂ hi hj hne ha hb hroom
        phase_eq := rfl
        flag_eq := rfl
        notification_zero := rfl
        vertex_eq := rfl
        vertices_eq := rfl
        remaining_eq := rfl
        seed_eq := rfl
        queue_eq := rfl
        active_eq := rfl
        pairs_eq := rfl
        skipped_eq := rfl
        pushes_eq := rfl
        pops_eq := rfl
        comparisons_eq := rfl
        notification_eq := rfl
        touched_eq := ?_
        buffer_eq := ?_
        arena_eq := ?_
        fuel_eq := ?_ }
      · change ((touched x).set (notificationCount x) (tail (slot s₂ (i+1)).2.1) |>.set (notificationCount x+1) (head (slot s₂ (j+1)).2.1) |>.take (notificationCount x+2)) = _
        rw [HeapWords.take_set_succ _ _ _ (by simpa using (show notificationCount x+1 < (touched x).length by omega)),HeapWords.take_set_succ _ _ _ (by omega)]
        simp [touchedPrefix,hia.1,hja.2.1]
      · change (((touched x).set (notificationCount x) (tail (slot s₂ (i+1)).2.1)).set (notificationCount x+1) (head (slot s₂ (j+1)).2.1)).length = _
        simp
      · change (slots (splice s₂ (i+1) (j+1))).length = _
        rw [splice_slots,hshape₂.2,hshape₁.2]
      · change fuel x-(N+M)-1 = fuel x-(1+(N+M))
        omega

end BlockFlow.Impl.Shortcut.StoreWords
