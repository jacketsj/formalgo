import BlockFlow.Impl.Shortcut.ControlGlobalStart
import BlockFlow.Impl.Shortcut.ControlGlobalRun
import BlockFlow.Gen.Shortcut.Store.Bounds

/-! The whole seeded physical countdown realizes the exact
initialized source run. Its public allocation covers the
harmonic pairing envelope, stale skips and every seeded
or subsequent queue insertion. Prefix safety excludes early
exit before all source work is finished. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Priority Engine.Library.ShortcutControlWords Engine.Library.ShortcutStoreWords BlockFlow.Gen.Shortcut

variable {n : Nat}

-- Sketch: The first n steps advance the reverse seed
-- cursor, and only the following phase change can finish.
theorem start_prefix (R P H : Nat) (s : Store) : ZeroPrefix (seed (n,R,P,H,s)) (n+1) := by
  intro j hj
  exact (seed_prefix _ rfl rfl j (by change j≤n-0;omega)).2.1

-- Sketch: Bound the reference run's counter differences
-- by the public pair allowance and the corresponding heap
-- arena. Compose the initial n+1-step seeding path with
-- the successful global path and its zero-flag prefixes.
-- The reference count identity pays its whole deadline.
theorem seeded_run_exact {D R P H : Nat} (hD : 0 < D) {s : Store} {es : List (Arc (TerminalVertex n))}
    (h : Rep D (BlockFlow.Impl.Shortcut.terminalIndex n) s (ArcStore.insertAll es ArcStore.empty))
    (hlen : es.length ≤ R) (hcap : R+2*P ≤ (slots s).length)
    (hP : GlobalStore.pairingBudget n R ≤ P) (hH : 2*Nat.clog 2 (n+2*P+1)+2≤H)
    (hv : ∀ a ∈ es, a.Valid) (hb : ∀ v ∈ TerminalVertex.originalList n, balance es v = 0) :
    ∃ out, (GlobalStore.start (TerminalVertex.originalList n) es).run=some out ∧
      GlobalStore.InitializedSpec (TerminalVertex.originalList n) es out ∧
      GlobalRep (BlockFlow.Impl.Shortcut.terminalIndex n) D (reverseResult (seed (n,R,P,H,s))) out := by
  let vs := TerminalVertex.originalList n
  let t := GlobalStore.start vs es
  let x := seed (n,R,P,H,s)
  let y := reverseStep^[n+1] x
  obtain ⟨out,hr,ho⟩ := GlobalStore.initialized_correct vs es (TerminalVertex.originalList_nodup n) hv hb
  have hy : StartExec D R P H s es y := start_exec h hH
  have ht := GlobalStore.start_valid vs es (TerminalVertex.originalList_nodup n)
  have hview : t.store.view=es := congrArg State.arcs (GlobalStore.start_logical vs es)
  have hv' : ∀ a ∈ t.store.view, a.Valid := by rw [hview]; exact hv
  have hb' : ∀ v,t.active v=true → balance t.store.view v=0 := by
    intro v hv
    rw [hview]
    exact hb v ((GlobalStore.activate_eq vs v).mp hv)
  have hn : vs.length=n := TerminalVertex.originalList_length n
  have hpair : out.pairs≤P := ho.pairings.trans (by
    rw [hn]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hlen)).trans hP)
  have hpush : out.pushes≤n+2*P := by have hp := ho.pushes; rw [hn] at hp; omega
  have hpop := ho.pops
  have hskip := ho.stale
  have hpmono : n≤out.pushes := by have hh := ho.run.push_mono; change vs.length≤out.pushes at hh; rwa [hn] at hh
  have hused : used (store y)=es.length := by rw [hy.store_eq,h.cursor]; exact (GlobalStore.start_resources vs es).1
  have hroom : RunRoom y t out (n+2*P) := by
    refine ⟨?_,?_,?_,hpush,by rw [hy.depth_eq]; exact hH⟩
    · rw [hused,hy.slots_eq]; change es.length+2*(out.pairs-0)≤_; omega
    · rw [hy.buffer_eq]; change 2*(out.pairs-0)≤_; omega
    · unfold HeapWords.room
      rw [hy.depth_eq,hy.heap_length]
      have hu := hy.heap_used
      change y.1.2.2.1.1+(H*(out.pops-0)+(H+1)*(out.pushes-vs.length)) ≤ _
      rw [hn,Nat.sub_zero]
      have he : (H+1)*n+(H+1)*(out.pushes-n)=(H+1)*out.pushes := by rw [← Nat.mul_add,Nat.add_sub_of_le hpmono]
      have hb₁ := Nat.mul_le_mul_left H hpop
      have hb₂ := Nat.mul_le_mul_left (2*H+1) hpush
      rw [Nat.add_mul,Nat.mul_assoc] at hb₂
      have he₂ : (2*H+1)*out.pushes=H*out.pushes+(H+1)*out.pushes := by ring
      have htotal := Nat.mul_le_mul_left (2*H+1) hpush
      rw [he₂] at htotal
      omega
  obtain ⟨N,hN,hpre,hcount⟩ := global_runFuel_exec hD hy.represented ht hv' hb' t.remainingCount le_rfl hr _ hroom
  have hcount' : N = out.pops+out.skipped+3*out.pairs+2*n := by
    change N+0+0+3*0=out.pops+out.skipped+3*out.pairs+2*vs.length at hcount
    rw [hn] at hcount
    omega
  have hdeadline : n+1+N≤fuel x := by
    change n+1+N≤4*n+2*R+9*P+1
    omega
  have he : reverseStep^[n+1+N] x=reverseStep^[N] y := by rw [Nat.add_comm (n+1) N,Function.iterate_add_apply]
  have hf : flag (reverseStep^[n+1+N] x)≠0 := by rw [he,hN.represented.flag_eq,ho.run.done]; decide
  have hpre' : ZeroPrefix x (n+1+N) := ZeroPrefix.append (start_prefix R P H s) hpre
  have he' := reverse_exact hpre' hf hdeadline
  rw [he] at he'
  exact ⟨out,hr,ho,he'.symm ▸ hN.represented⟩

end BlockFlow.Impl.Shortcut.StoreWords
