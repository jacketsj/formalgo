import Applications.Breadth
import Mathlib.Logic.Function.Basic

namespace Applications.FifoScan

open BFSTrial
open scoped BigOperators

variable {n : ℕ}

structure State (n : ℕ) where
  queue : List (Fin n)
  distance : Fin n → Option ℕ
  rest : Fin n → List (Fin n)

def initial (adj : Fin n → List (Fin n)) (root : Fin n) : State n :=
  ⟨[root], fun v => if v = root then some 0 else none, adj⟩

def consume (s : State n) (u : Fin n) (es : List (Fin n)) : State n :=
  {s with rest := Function.update s.rest u es}

def enqueue (s : State n) (v : Fin n) (d : ℕ) : State n :=
  {s with queue := s.queue ++ [v], distance := Function.update s.distance v (some d)}

def step (s : State n) : State n :=
  match s.queue with
  | [] => s
  | u :: us =>
    match s.rest u with
    | [] => {s with queue := us}
    | v :: es =>
      let t := consume s u es
      match s.distance v with
      | some _ => t
      | none => enqueue t v ((s.distance u).getD 0 + 1)

def run : ℕ → State n → State n
  | 0, s => s
  | fuel+1, s => run fuel (step s)

def budget (adj : Fin n → List (Fin n)) : ℕ := n + ∑ u, (adj u).length

def Known (s : State n) (u : Fin n) (d : ℕ) : Prop := s.distance u = some d

def EdgeBound (s : State n) (u v : Fin n) : Prop :=
  ∃ a b, Known s u a ∧ Known s v b ∧ b ≤ a+1

def Preserves (s t : State n) : Prop := ∀ u d, Known s u d → Known t u d

private theorem known_eq {s : State n} {u : Fin n} {a b : ℕ}
    (ha : Known s u a) (hb : Known s u b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

private theorem bound_preserved {s t : State n} (h : Preserves s t) {u v : Fin n} :
    EdgeBound s u v → EdgeBound t u v := by
  rintro ⟨a, b, ha, hb, hle⟩
  exact ⟨a, b, h _ _ ha, h _ _ hb, hle⟩

structure Valid (adj : Fin n → List (Fin n)) (r : Fin n) (s : State n) : Prop where
  nodup : s.queue.Nodup
  previous : ∀ u d, Known s u (d+1) → ∃ v, Known s v d
  root : Known s r 0
  witness : ∀ u d, Known s u d → Walk (BreadthApplication.graph adj) r d u
  queued : ∀ u ∈ s.queue, ∃ d, Known s u d
  drained : ∀ u d, Known s u d → u ∉ s.queue → s.rest u = []
  pending : ∀ u v, v ∈ s.rest u → v ∈ adj u
  processed : ∀ u v, v ∈ adj u → v ∈ s.rest u ∨ EdgeBound s u v
  order : s.queue.Pairwise (fun u v => ∀ a b, Known s u a → Known s v b → a ≤ b)
  upper : ∀ u ∈ s.queue, ∀ v a b, Known s u a → Known s v b → b ≤ a+1

theorem valid_initial (adj : Fin n → List (Fin n)) (r : Fin n) :
    Valid adj r (initial adj r) := by
  have hr : Known (initial adj r) r 0 := by simp [Known, initial]
  have onlyRoot (u d) (h : Known (initial adj r) u d) : u = r ∧ d = 0 := by
    by_cases he : u = r <;> simp_all [Known, initial]
  refine ⟨by simp [initial], ?_, hr, ?_, ?_, ?_, fun _ _ h => h, fun _ _ h => Or.inl h, by simp [initial], ?_⟩
  · intro u d h
    have := (onlyRoot _ _ h).2
    omega
  · intro u d h
    obtain ⟨rfl, rfl⟩ := onlyRoot _ _ h
    exact .zero
  · intro u hu
    have : u = r := by simpa [initial] using hu
    subst u
    exact ⟨0, hr⟩
  · intro u d h hu
    have := (onlyRoot _ _ h).1
    subst u
    exact (hu (by simp [initial])).elim
  · intro u hu v a b ha hb
    have ha' := (onlyRoot _ _ ha).2
    have hb' := (onlyRoot _ _ hb).2
    omega

private theorem valid_pop {adj : Fin n → List (Fin n)} {r u : Fin n}
    {s : State n} {us : List (Fin n)} (h : Valid adj r s)
    (hq : s.queue = u :: us) (hr : s.rest u = []) :
    Valid adj r {s with queue := us} := by
  refine ⟨?_, h.previous, h.root, h.witness, ?_, ?_, h.pending, h.processed, ?_, ?_⟩
  · have hn := h.nodup
    rw [hq] at hn
    exact (List.nodup_cons.mp hn).2
  · exact fun v hv => h.queued v (hq ▸ List.mem_cons_of_mem _ hv)
  · intro v d hd hv
    by_cases he : v = u
    · simpa [he] using hr
    · exact h.drained v d hd (by simpa [hq, he] using hv)
  · have ho := h.order
    rw [hq] at ho
    exact (List.pairwise_cons.mp ho).2
  · exact fun v hv => h.upper v (hq ▸ List.mem_cons_of_mem _ hv)

private theorem preserve_enqueue {s : State n} {v : Fin n} {d : ℕ}
    (hv : s.distance v = none) : Preserves s (enqueue s v d) := by
  intro x k hx
  have hne : x ≠ v := by
    intro he
    subst x
    simp [Known, hv] at hx
  simpa [Known, enqueue, Function.update_of_ne hne] using hx

private theorem valid_probe {adj : Fin n → List (Fin n)} {r u v : Fin n}
    {s : State n} {us es : List (Fin n)} (h : Valid adj r s)
    (hq : s.queue = u :: us) (hr : s.rest u = v :: es) :
    Valid adj r (step s) := by
  let t := consume s u es
  have huq : u ∈ s.queue := by simp [hq]
  obtain ⟨d, hd⟩ := h.queued u huq
  have hd' : s.distance u = some d := hd
  have hedge : v ∈ adj u := h.pending u v (hr ▸ (List.mem_cons_self ..))
  have hrest (x y : Fin n) : y ∈ t.rest x → y ∈ s.rest x := by
    by_cases he : x = u
    · subst x
      simp only [t, consume, Function.update_self, hr]
      exact List.mem_cons_of_mem _
    · simp [t, consume, Function.update_of_ne he]
  have hprocess (z : State n) (hp : Preserves s z) (hz : z.rest = t.rest)
      (hb : EdgeBound z u v) : ∀ x y, y ∈ adj x → y ∈ z.rest x ∨ EdgeBound z x y := by
    intro x y hy
    rcases h.processed x y hy with hm | hb'
    · by_cases he : x = u
      · subst x
        rw [hr] at hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inr hb
        · exact Or.inl (by simpa [hz, t, consume] using hm)
      · exact Or.inl (by simpa [hz, t, consume, Function.update_of_ne he] using hm)
    · exact Or.inr (bound_preserved hp hb')
  cases hv : s.distance v with
  | some k =>
    have he : step s = t := by simp [step, hq, hr, hv, t]
    have hb : EdgeBound t u v := ⟨d, k, hd, hv, h.upper u huq v d k hd hv⟩
    rw [he]
    refine ⟨h.nodup, h.previous, h.root, h.witness, h.queued, ?_, ?_,
      hprocess t (fun _ _ h => h) rfl hb, h.order, h.upper⟩
    · intro x k hx hn
      have hne : x ≠ u := fun he => hn (he.symm ▸ huq)
      simpa [t, consume, Function.update_of_ne hne] using h.drained x k hx hn
    · exact fun x y hy => h.pending x y (hrest x y hy)
  | none =>
    let z := enqueue t v (d+1)
    have he : step s = z := by simp [step, hq, hr, hv, hd', z, t]
    have hp : Preserves s z := preserve_enqueue (s := t) hv
    have hvz : Known z v (d+1) := by simp [Known, z, enqueue]
    have hlabel (x k) (hx : Known z x k) : Known s x k ∨ (x = v ∧ k = d+1) := by
      by_cases he : x = v
      · subst x
        exact Or.inr ⟨rfl, known_eq hx hvz⟩
      · exact Or.inl (by simpa [Known, z, enqueue, t, consume, Function.update_of_ne he] using hx)
    have hq_old (x : Fin n) (hx : x ∈ s.queue) : x ≠ v := by
      intro he
      subst x
      obtain ⟨k, hk⟩ := h.queued v hx
      simp [Known, hv] at hk
    have hq_label (x k) (hx : x ∈ s.queue) (hk : Known z x k) : Known s x k :=
      (hlabel x k hk).resolve_right (fun he => hq_old x hx he.1)
    have hb : EdgeBound z u v := ⟨d, d+1, hp _ _ hd, hvz, le_rfl⟩
    rw [he]
    refine ⟨?_, ?_, hp _ _ h.root, ?_, ?_, ?_, ?_, hprocess z hp rfl hb, ?_, ?_⟩
    · change (s.queue ++ [v]).Nodup
      exact List.nodup_append.mpr ⟨h.nodup, by simp, fun x hx y hy he =>
        hq_old x hx (he.trans (by simpa using hy))⟩
    · intro x k hk
      rcases hlabel x (k+1) hk with hold | ⟨_, he⟩
      · obtain ⟨y, hy⟩ := h.previous x k hold
        exact ⟨y, hp _ _ hy⟩
      · have : k = d := by omega
        subst k
        exact ⟨u, hp _ _ hd⟩
    · intro x k hk
      rcases hlabel x k hk with hold | ⟨rfl, rfl⟩
      · exact h.witness x k hold
      · exact .hop (h.witness u d hd) (by simpa [BreadthApplication.graph] using hedge)
    · intro x hx
      change x ∈ s.queue ++ [v] at hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨k, hk⟩ := h.queued x hx
        exact ⟨k, hp _ _ hk⟩
      · simp at hx
        subst x
        exact ⟨_, hvz⟩
    · intro x k hk hn
      change x ∉ s.queue ++ [v] at hn
      have hnold : x ∉ s.queue := fun hm => hn (List.mem_append_left _ hm)
      have hne : x ≠ v := by
        intro he
        subst x
        exact hn (by simp)
      have hxu : x ≠ u := fun he => hnold (he.symm ▸ huq)
      simpa [z, enqueue, t, consume, Function.update_of_ne hxu] using
        h.drained x k ((hlabel x k hk).resolve_right (fun h => hne h.1)) hnold
    · exact fun x y hy => h.pending x y (hrest x y hy)
    · change (s.queue ++ [v]).Pairwise _
      apply List.pairwise_append.mpr
      refine ⟨?_, by simp, ?_⟩
      · exact h.order.imp_of_mem (fun hx hy hor a b ha hb =>
          hor a b (hq_label _ _ hx ha) (hq_label _ _ hy hb))
      · intro x hx y hy a b ha hb
        have : y = v := by simpa using hy
        subst y
        rw [known_eq hb hvz]
        exact h.upper u huq x d a hd (hq_label x a hx ha)
    · intro x hx y a b ha hb
      change x ∈ s.queue ++ [v] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have hao := hq_label x a hx ha
        rcases hlabel y b hb with hbo | ⟨_, rfl⟩
        · exact h.upper x hx y a b hao hbo
        · have hle : d ≤ a := by
            rw [hq] at hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact (known_eq hd hao).le
            · have ho := h.order
              rw [hq] at ho
              exact (List.pairwise_cons.mp ho).1 x hx d a hd hao
          omega
      · have : x = v := by simpa using hx
        subst x
        have hae := known_eq ha hvz
        rcases hlabel y b hb with hbo | ⟨_, rfl⟩
        · have := h.upper u huq y d b hd hbo
          omega
        · omega

theorem valid_step {adj : Fin n → List (Fin n)} {r : Fin n} {s : State n}
    (h : Valid adj r s) : Valid adj r (step s) := by
  cases hq : s.queue with
  | nil => simpa [step, hq] using h
  | cons u us =>
    cases hr : s.rest u with
    | nil => simpa [step, hq, hr] using valid_pop h hq hr
    | cons v es => exact valid_probe h hq hr

theorem Valid.distance_lt {adj : Fin n → List (Fin n)} {r u : Fin n}
    {s : State n} {d : ℕ} (h : Valid adj r s) (hk : Known s u d) : d < n := by
  classical
  have hex (j : ℕ) (hj : j ≤ d) : ∃ v, Known s v j := by
    induction d generalizing u with
    | zero =>
      have : j = 0 := by omega
      subst j
      exact ⟨u, hk⟩
    | succ d ih =>
      by_cases he : j = d+1
      · subst j
        exact ⟨u, hk⟩
      · obtain ⟨v, hv⟩ := h.previous u d hk
        exact ih hv (by omega)
  let f (j : Fin (d+1)) := Classical.choose (hex j.val (by omega))
  have hf (j : Fin (d+1)) : Known s (f j) j.val := Classical.choose_spec (hex j.val (by omega))
  have hinj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    exact known_eq (hf i) (he.symm ▸ hf j)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hc
  omega

def remaining (rest : Fin n → List (Fin n)) : ℕ := ∑ u, (rest u).length

def unmarked (distance : Fin n → Option ℕ) : ℕ :=
  ∑ u, if distance u = none then 1 else 0

def rank (s : State n) : ℕ := s.queue.length + unmarked s.distance + remaining s.rest

private theorem sum_drop (f g : Fin n → ℕ) (u : Fin n)
    (hu : f u + 1 = g u) (h : ∀ v ≠ u, f v = g v) :
    (∑ v, f v) + 1 = ∑ v, g v := by
  have hm : u ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.sum_erase_add _ _ hm, ← Finset.sum_erase_add _ _ hm]
  have he : (∑ v ∈ Finset.univ.erase u, f v) = ∑ v ∈ Finset.univ.erase u, g v :=
    Finset.sum_congr rfl (fun v hv => h v (Finset.ne_of_mem_erase hv))
  rw [he, Nat.add_assoc, hu]

theorem rank_initial (adj : Fin n → List (Fin n)) (r : Fin n) :
    rank (initial adj r) = budget adj := by
  have h := sum_drop (fun u => if (initial adj r).distance u = none then 1 else 0)
    (fun _ => 1) r (by simp [initial]) (fun _ hn => by simp [initial, hn])
  change unmarked (initial adj r).distance + 1 = ∑ _ : Fin n, (1 : ℕ) at h
  simp at h
  change 1 + unmarked (initial adj r).distance + remaining adj = _
  unfold budget remaining
  omega

/-- A nonempty queue always consumes one adjacency cell or one vertex pop.
Enqueueing a vertex transfers its unused visit allowance into the queue. -/
theorem rank_step {adj : Fin n → List (Fin n)} {r : Fin n} {s : State n}
    (_h : Valid adj r s) (hne : s.queue ≠ []) :
    rank (step s) + 1 = rank s := by
  cases hq : s.queue with
  | nil => exact (hne hq).elim
  | cons u us =>
    cases hr : s.rest u with
    | nil => simp [rank, step, hq, hr]; omega
    | cons v es =>
      have hd : remaining (consume s u es).rest + 1 = remaining s.rest := by
        apply sum_drop _ _ u
        · simp [consume, hr]
        · intro x hx
          simp [consume, Function.update_of_ne hx]
      cases hv : s.distance v with
      | some k =>
        have hs : step s = consume s u es := by simp [step, hq, hr, hv]
        rw [hs]
        change s.queue.length + unmarked s.distance + remaining (consume s u es).rest + 1 = _
        unfold rank
        omega
      | none =>
        let d := (s.distance u).getD 0 + 1
        have hs : step s = enqueue (consume s u es) v d := by simp [step, hq, hr, hv, d]
        have hm : unmarked (enqueue (consume s u es) v d).distance + 1 =
            unmarked s.distance := by
          apply sum_drop _ _ v
          · simp [enqueue, hv]
          · intro x hx
            simp [enqueue, consume, Function.update_of_ne hx]
        rw [hs]
        simp only [rank, enqueue, consume, List.length_append, List.length_cons,
          List.length_nil, Nat.zero_add] at hm ⊢
        simp only [consume] at hd
        omega

theorem valid_run {adj : Fin n → List (Fin n)} {r : Fin n} {s : State n}
    (fuel : ℕ) (h : Valid adj r s) : Valid adj r (run fuel s) := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih => exact ih (valid_step h)

private theorem run_empty (s : State n) (hq : s.queue = []) (fuel : ℕ) :
    run fuel s = s := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => simpa [run, step, hq] using ih

theorem run_add (a b : ℕ) (s : State n) : run (a+b) s = run b (run a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (step s)

theorem terminated {adj : Fin n → List (Fin n)} {r : Fin n} {s : State n}
    (fuel : ℕ) (h : Valid adj r s) (hf : rank s ≤ fuel) :
    (run fuel s).queue = [] := by
  induction fuel generalizing s with
  | zero =>
    by_contra hn
    have hr := rank_step h hn
    change s.queue ≠ [] at hn
    omega
  | succ fuel ih =>
    by_cases hq : s.queue = []
    · rw [run_empty s hq]
      exact hq
    · have hr := rank_step h hq
      exact ih (valid_step h) (by omega)

private theorem walk_bound {adj : Fin n → List (Fin n)} {r u : Fin n} {s : State n}
    (h : Valid adj r s) (hq : s.queue = []) {k : ℕ}
    (hw : Walk (BreadthApplication.graph adj) r k u) : ∃ d, Known s u d ∧ d ≤ k := by
  induction hw with
  | zero => exact ⟨0, h.root, le_rfl⟩
  | @hop k u v hw he ih =>
    obtain ⟨d, hd, hdk⟩ := ih
    have hr := h.drained u d hd (by simp [hq])
    have hmem : v ∈ adj u := by simpa [BreadthApplication.graph] using he
    rcases h.processed u v hmem with hp | ⟨a, b, ha, hb, hba⟩
    · simp [hr] at hp
    · have := known_eq ha hd
      exact ⟨b, hb, by omega⟩

/-- With at least one unit of fuel per vertex and adjacency entry, the event
loop has emptied the queue and returns every shortest distance. Further
fuel leaves the result unchanged. -/
theorem complete (adj : Fin n → List (Fin n)) (r : Fin n) (fuel : ℕ)
    (hf : budget adj ≤ fuel) :
    (run fuel (initial adj r)).queue = [] ∧
    ∀ v, match (run fuel (initial adj r)).distance v with
    | none => ∀ k, ¬ Walk (BreadthApplication.graph adj) r k v
    | some d => Walk (BreadthApplication.graph adj) r d v ∧
                ∀ k, Walk (BreadthApplication.graph adj) r k v → d ≤ k := by
  let s := run fuel (initial adj r)
  have h : Valid adj r s := valid_run fuel (valid_initial adj r)
  have hq : s.queue = [] := terminated fuel (valid_initial adj r) (by rwa [rank_initial])
  refine ⟨hq, ?_⟩
  intro v
  change match s.distance v with
    | none => _
    | some d => _
  cases hd : s.distance v with
  | none =>
    intro k hw
    obtain ⟨a, ha, _⟩ := walk_bound h hq hw
    simp [Known, hd] at ha
  | some d =>
    refine ⟨h.witness v d hd, ?_⟩
    intro k hw
    obtain ⟨a, ha, hak⟩ := walk_bound h hq hw
    exact known_eq (s := s) hd ha ▸ hak

theorem extra_fuel (adj : Fin n → List (Fin n)) (r : Fin n) (fuel extra : ℕ)
    (hf : budget adj ≤ fuel) :
    run (fuel+extra) (initial adj r) = run fuel (initial adj r) := by
  rw [run_add]
  exact run_empty _ (complete adj r fuel hf).1 extra

end Applications.FifoScan
