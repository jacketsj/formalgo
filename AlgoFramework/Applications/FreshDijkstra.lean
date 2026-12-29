import Engine.Materialize

/-! Dijkstra's algorithm on finite directed adjacency lists. The weight of
an edge is a natural number, so relaxation is monotone and inflationary.
Repeated entries are allowed and count separately towards the work bound. -/
namespace FreshDijkstra

open scoped BigOperators

abbrev Graph (K : Type) := K → List (K × Nat)

variable {K : Type}

/-- A finite walk records successive destination vertices and edge weights.
There is no restriction on revisiting vertices. -/
inductive Walk (g : Graph K) (src : K) : K → List (K × Nat) → Prop where
  | nil : Walk g src src []
  | snoc {u : K} {steps : List (K × Nat)} {e : K × Nat} :
      Walk g src u steps → e ∈ g u → Walk g src e.1 (steps ++ [e])

/-- The cost is obtained independently by summing the weights of the walk. -/
def WalkCost (g : Graph K) (src k : K) (d : Nat) : Prop :=
  ∃ steps, Walk g src k steps ∧ (steps.map Prod.snd).sum = d

/-- Start with the source at distance zero, and extend every accepted
label across the adjacency entries of its destination. -/
def routing (g : Graph K) (src : K) : Engine.Routing K Nat (K × Nat) where
  seeds := [(src, 0)]
  rules := g
  fire := fun d e => (e.1, d + e.2)

theorem realizes (g : Graph K) (src : K) :
    (routing g src).Realizes id (WalkCost g src) := by
  apply Engine.Routing.Realizes.of_induction
  · intro a b e hab
    change a ≤ b at hab
    exact ⟨rfl, Nat.add_le_add_right hab e.2⟩
  · intro v e
    change v ≤ v + e.2
    omega
  · intro k v h
    change (k, v) ∈ [(src, 0)] at h
    have eq := Prod.mk.inj (List.mem_singleton.mp h)
    obtain ⟨rfl, rfl⟩ := eq
    exact ⟨[], Walk.nil, rfl⟩
  · intro k v e hv he
    change e ∈ g k at he
    obtain ⟨steps, hw, rfl⟩ := hv
    refine ⟨steps ++ [e], Walk.snoc hw he, ?_⟩
    simp [routing, List.sum_append]
  · intro P hseed hstep k v hv
    obtain ⟨steps, hw, rfl⟩ := hv
    induction hw with
    | nil =>
      exact hseed (k := src) (v := 0) (by simp [routing])
    | @snoc u steps e hw he ih =>
      have hx := hstep (k := u) (v := (steps.map Prod.snd).sum) (e := e) ih he
      simpa [routing, List.sum_append] using hx

variable [Fintype K] [DecidableEq K]

/-- One source entry plus all adjacency entries, with multiplicity. -/
def inputVolume (g : Graph K) : Nat := 1 + ∑ k, (g k).length

/-- The actual measured leftist-heap execution. The functional dictionary
stores the first extracted label per vertex, so later duplicates are stale
and emit no new relaxation requests. -/
def run (g : Graph K) (src : K) :=
  (routing g src).run id Engine.Dictionary.functional (.heap _)

/-- Read the corresponding settled distance from the same execution. -/
def distance (g : Graph K) (src k : K) : Option Nat :=
  (routing g src).output id Engine.Dictionary.functional (.heap _) k

/-- Every returned distance is attained by a walk and is at most the cost
of every walk to that destination. Absence is exactly unreachability.
Pushes and successful pops are bounded by the input volume, and the charge
counts comparisons of heap keys, including work on stale entries. -/
theorem dijkstra (g : Graph K) (src : K) :
    (∀ k, match distance g src k with
      | none => ¬ ∃ w, WalkCost g src k w
      | some d => WalkCost g src k d ∧ ∀ w, WalkCost g src k w → d ≤ w) ∧
    (run g src).pushes ≤ inputVolume g ∧
    (run g src).pops ≤ inputVolume g ∧
    (run g src).charge ≤
      (1 + 3 * Nat.log 2 (inputVolume g + 1)) * inputVolume g := by
  obtain ⟨opt, work⟩ := (realizes g src).heap Engine.Dictionary.functional
  refine ⟨fun k => ?_, work⟩
  exact Engine.Optimum.casesOn (out := distance g src) opt k id (fun _ => id)

end FreshDijkstra
