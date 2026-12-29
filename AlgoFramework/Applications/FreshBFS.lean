import Engine.Fifo
import Engine.Closure
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Dedup

namespace FreshBFS

abbrev Graph (n : ℕ) := Fin n → List (Fin n)
abbrev Entry (n : ℕ) := Fin n × ℕ

variable {n : ℕ}

/-- A walk may repeat vertices and edges. Its index counts exactly its hops. -/
inductive Walk (g : Graph n) (source : Fin n) : Fin n → ℕ → Prop
  | nil : Walk g source source 0
  | hop {v w k} : Walk g source v k → w ∈ g v → Walk g source w (k+1)

structure Labels (n : ℕ) where
  seen : Finset (Fin n)
  hops : Fin n → ℕ

def initial (source : Fin n) : Labels n :=
  ⟨{source}, fun _ => 0⟩

/-- Discover each previously unseen neighbor exactly once, even if the
adjacency list contains duplicate arcs. -/
def fresh (g : Graph n) (s : Labels n) (v : Fin n) : List (Fin n) :=
  ((g v).filter (fun w => decide (w ∉ s.seen))).dedup

def advance (g : Graph n) (s : Labels n) (x : Entry n) : Labels n :=
  ⟨s.seen ∪ (fresh g s x.1).toFinset,
    fun w => if w ∈ fresh g s x.1 then x.2+1 else s.hops w⟩

/-- The engine's batch push processes its input right to left.
Reverse the batch so the FIFO visits neighbors in their list order. -/
def batch (g : Graph n) (s : Labels n) (x : Entry n) : List (Entry n) :=
  ((fresh g s x.1).map (fun w => (w, x.2+1))).reverse

def expand (g : Graph n) (s : Labels n) (x : Entry n) :
    Labels n × List (Entry n) :=
  (advance g s x, batch g s x)

def run (g : Graph n) (source : Fin n) : Engine.Priority.Worklist.Run (Labels n) :=
  Engine.Priority.Worklist.run (Engine.Fifo.meter (Entry n)) (expand g) n
    (initial source) [(source, 0)]

def solve (g : Graph n) (source target : Fin n) : Option ℕ :=
  let s := (run g source).state
  if target ∈ s.seen then some (s.hops target) else none

private theorem mem_fresh {g : Graph n} {s : Labels n} {v w : Fin n} :
    w ∈ fresh g s v ↔ w ∈ g v ∧ w ∉ s.seen := by
  simp [fresh, List.mem_dedup]

private theorem mem_batch {g : Graph n} {s : Labels n} {x y : Entry n} :
    y ∈ (batch g s x).reverse ↔ y.1 ∈ fresh g s x.1 ∧ y.2 = x.2+1 := by
  rcases y with ⟨v, k⟩
  simp [batch, eq_comm]

private theorem seen_advance {g : Graph n} {s : Labels n} {x : Entry n} {w : Fin n} :
    w ∈ (advance g s x).seen ↔ w ∈ s.seen ∨ w ∈ fresh g s x.1 := by
  simp [advance]

private theorem hops_old {g : Graph n} {s : Labels n} {x : Entry n} {w : Fin n}
    (hw : w ∈ s.seen) : (advance g s x).hops w = s.hops w := by
  have hn : w ∉ fresh g s x.1 := fun hf => (mem_fresh.mp hf).2 hw
  simp [advance, hn]

private theorem hops_fresh {g : Graph n} {s : Labels n} {x : Entry n} {w : Fin n}
    (hw : w ∈ fresh g s x.1) : (advance g s x).hops w = x.2+1 := by
  simp [advance, hw]

/-- The queue holds labeled vertices. Vertices removed from the queue
have relaxed every outgoing edge. The FIFO distances are nondecreasing,
and no assigned label is more than one hop beyond any pending label. -/
private structure Inv (g : Graph n) (source : Fin n)
    (s : Labels n) (q : List (Entry n)) : Prop where
  root : source ∈ s.seen ∧ s.hops source = 0
  sound : ∀ ⦃v⦄, v ∈ s.seen → Walk g source v (s.hops v)
  labeled : ∀ ⦃x⦄, x ∈ q → x.1 ∈ s.seen ∧ s.hops x.1 = x.2
  closed : ∀ ⦃v⦄, v ∈ s.seen → (v, s.hops v) ∉ q →
    ∀ w ∈ g v, w ∈ s.seen ∧ s.hops w ≤ s.hops v+1
  ordered : q.Pairwise (fun a b => a.2 ≤ b.2)
  window : ∀ ⦃x⦄, x ∈ q → ∀ ⦃v⦄, v ∈ s.seen → s.hops v ≤ x.2+1

private theorem init_inv (g : Graph n) (source : Fin n) :
    Inv g source (initial source) [(source, 0)] := by
  constructor
  · simp [initial]
  · intro v hv
    have hv' : v = source := by simpa [initial] using hv
    subst v
    exact Walk.nil
  · intro x hx
    have hx' := List.mem_singleton.mp hx
    subst x
    simp [initial]
  · intro v hv hn
    have hv' : v = source := by simpa [initial] using hv
    subst v
    simp [initial] at hn
  · simp
  · intro x hx v hv
    simp [initial]

private theorem step_inv {g : Graph n} {source : Fin n} {s : Labels n}
    {x : Entry n} {q : List (Entry n)} (I : Inv g source s (x :: q)) :
    Inv g source (advance g s x) (q ++ (batch g s x).reverse) := by
  have head := I.labeled (List.mem_cons_self)
  have tail_label : ∀ y ∈ q, y.1 ∈ s.seen ∧ s.hops y.1 = y.2 :=
    fun y hy => I.labeled (List.mem_cons_of_mem x hy)
  have old_window : ∀ v ∈ s.seen, s.hops v ≤ x.2+1 :=
    fun v hv => I.window List.mem_cons_self hv
  constructor
  · exact ⟨seen_advance.mpr (Or.inl I.root.1), (hops_old I.root.1).trans I.root.2⟩
  · intro v hv
    rcases seen_advance.mp hv with hv | hf
    · rw [hops_old hv]
      exact I.sound hv
    · rw [hops_fresh hf]
      have h := I.sound head.1
      rw [head.2] at h
      exact Walk.hop h (mem_fresh.mp hf).1
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨hv, hd⟩ := tail_label y hy
      exact ⟨seen_advance.mpr (Or.inl hv), (hops_old hv).trans hd⟩
    · obtain ⟨hf, hd⟩ := mem_batch.mp hy
      exact ⟨seen_advance.mpr (Or.inr hf), (hops_fresh hf).trans hd.symm⟩
  · intro v hv hn w hw
    have ho : v ∈ s.seen := by
      rcases seen_advance.mp hv with ho | hf
      · exact ho
      · exfalso
        apply hn
        apply List.mem_append.mpr
        exact Or.inr (mem_batch.mpr ⟨hf, hops_fresh hf⟩)
    have hnot : (v, s.hops v) ∉ q := by
      intro hm
      apply hn
      rw [hops_old ho]
      exact List.mem_append.mpr (Or.inl hm)
    by_cases hsame : v = x.1
    · subst v
      rw [hops_old head.1, head.2]
      by_cases hwo : w ∈ s.seen
      · exact ⟨seen_advance.mpr (Or.inl hwo), by rw [hops_old hwo]; exact old_window w hwo⟩
      · have hf := mem_fresh.mpr ⟨hw, hwo⟩
        exact ⟨seen_advance.mpr (Or.inr hf), by rw [hops_fresh hf]⟩
    · have hp : (v, s.hops v) ∉ x :: q := by
        intro hm
        rcases List.mem_cons.mp hm with heq | hm
        · exact hsame (congrArg Prod.fst heq)
        · exact hnot hm
      obtain ⟨hwo, hd⟩ := I.closed ho hp w hw
      exact ⟨seen_advance.mpr (Or.inl hwo), by rw [hops_old hwo, hops_old ho]; exact hd⟩
  · apply List.pairwise_append.mpr
    refine ⟨(List.pairwise_cons.mp I.ordered).2, ?_, ?_⟩
    · rw [batch, List.reverse_reverse, List.pairwise_map]
      exact List.pairwise_of_forall (fun _ _ => le_rfl)
    · intro a ha b hb
      have old := old_window a.1 (tail_label a ha).1
      have hlabel := (tail_label a ha).2
      have hbatch := (mem_batch.mp hb).2
      omega
  · intro y hy v hv
    rcases List.mem_append.mp hy with hy | hy
    · rcases seen_advance.mp hv with ho | hf
      · rw [hops_old ho]
        exact I.window (List.mem_cons_of_mem x hy) ho
      · rw [hops_fresh hf]
        have hle := (List.pairwise_cons.mp I.ordered).1 y hy
        omega
    · have hd := (mem_batch.mp hy).2
      rcases seen_advance.mp hv with ho | hf
      · rw [hops_old ho]
        have hle := old_window v ho
        omega
      · rw [hops_fresh hf]
        omega

private def potential (s : Labels n) : ℕ := n - s.seen.card

/-- Each generated item consumes one previously undiscovered vertex. -/
private theorem balance (g : Graph n) (s : Labels n) (x : Entry n) :
    (batch g s x).length + potential (advance g s x) = potential s := by
  have hdisj : Disjoint s.seen (fresh g s x.1).toFinset := by
    apply Finset.disjoint_left.mpr
    intro w hw hf
    exact (mem_fresh.mp (List.mem_toFinset.mp hf)).2 hw
  have hc := Finset.card_union_of_disjoint hdisj
  have hlen : (fresh g s x.1).toFinset.card = (fresh g s x.1).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  have hb : (advance g s x).seen.card ≤ n := by
    simpa using (advance g s x).seen.card_le_univ
  change (s.seen ∪ (fresh g s x.1).toFinset).card ≤ n at hb
  simp only [potential, advance, batch, List.length_reverse, List.length_map]
  omega

private theorem run_spec (g : Graph n) (source : Fin n) :
    Inv g source (run g source).state [] ∧
      (run g source).pushes ≤ n ∧ (run g source).pops ≤ n := by
  have enough : ([(source, 0)] : List (Entry n)).length + potential (initial source) ≤ n := by
    have := source.isLt
    simp [potential, initial]
    omega
  obtain ⟨hi, hpush, hpop, _⟩ := Engine.Fifo.complete (expand g) potential
    (initial source) [(source, 0)] (Inv g source) (by simpa using init_inv g source)
    (fun _ _ _ h => step_inv h) (fun s x => (balance g s x).le) n enough
  exact ⟨hi, hpush.trans enough, hpop.trans enough⟩

private def transitions (g : Graph n) (source : Fin n) : Engine.Transitions (Fin n) Unit :=
  ⟨fun v => v = source, fun v _ w => w ∈ g v⟩

/-- The independent walk specification agrees with the history statistic. -/
private theorem walk_attains (g : Graph n) (source v : Fin n) (k : ℕ) :
    (transitions g source).Attains (@List.length Unit) v k ↔ Walk g source v k := by
  constructor
  · rintro ⟨xs, t, rfl⟩
    induction t with
    | @start u hu =>
      change u = source at hu
      subst u
      exact Walk.nil
    | step _ he ih =>
      simpa using Walk.hop ih he
  · intro h
    induction h with
    | nil => exact ⟨[], .start rfl, rfl⟩
    | hop _ he ih =>
      obtain ⟨xs, t, hlen⟩ := ih
      exact ⟨xs ++ [()], t.step he, by simp [hlen]⟩

private theorem solve_optimum (g : Graph n) (source : Fin n) :
    Engine.Optimum (Walk g source) (· ≤ ·) (solve g source) := by
  have I := (run_spec g source).1
  let s := (run g source).state
  have found {v : Fin n} {k : ℕ} :
      solve g source v = some k ↔ v ∈ s.seen ∧ s.hops v = k := by
    simp [solve, s]
  have cert : (transitions g source).Closed Engine.Accumulator.length (· ≤ ·) (solve g source) := by
    constructor
    · intro v k eq
      obtain ⟨hv, rfl⟩ := found.mp eq
      exact (walk_attains ..).mpr (I.sound hv)
    · intro v hv
      change v = source at hv
      subst v
      exact ⟨0, found.mpr I.root, le_rfl⟩
    · intro v w k e eq he
      obtain ⟨hv, rfl⟩ := found.mp eq
      obtain ⟨hw, hle⟩ := I.closed hv (by simp) w he
      exact ⟨_, found.mpr ⟨hw, rfl⟩, hle⟩
  have opt := cert.optimum Nat.le_trans (fun _ _ _ h => Nat.succ_le_succ h)
  have model : (transitions g source).Attains (@List.length Unit) = Walk g source := by
    funext v k
    exact propext (walk_attains g source v k)
  rwa [model] at opt

/-- The executable FIFO returns precisely the minimum hop count. -/
theorem solve_some_iff (g : Graph n) (source target : Fin n) (k : ℕ) :
    solve g source target = some k ↔
      Walk g source target k ∧ ∀ j, Walk g source target j → k ≤ j :=
  (solve_optimum g source).found_iff (fun _ _ => Nat.le_antisymm)

/-- Failure is exactly the absence of any finite walk to the target. -/
theorem solve_none_iff (g : Graph n) (source target : Fin n) :
    solve g source target = none ↔ ¬ ∃ k, Walk g source target k :=
  (solve_optimum g source).absent target

/-- All actual insertions, successful removals, and elements moved
by rear-list reversals are bounded individually by the vertex count. -/
theorem queue_work (g : Graph n) (source : Fin n) :
    (run g source).pushes ≤ n ∧ (run g source).pops ≤ n ∧
      (run g source).charge ≤ n ∧
      (run g source).pushes + (run g source).pops + (run g source).charge ≤ 3*n := by
  obtain ⟨_, hp, hr⟩ := run_spec g source
  have hc : (run g source).charge ≤ (run g source).pushes :=
    Engine.Fifo.charge (expand g) n (initial source) [(source, 0)]
  exact ⟨hp, hr, by omega, by omega⟩

end FreshBFS
