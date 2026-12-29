import Engine.Schedule
import Engine.Realization

/-! Compile a finite routing system once a representation and scheduler
have been selected. The source certificate stays unchanged. -/
namespace Engine.Routing
variable {K V E : Type} [Fintype K] [DecidableEq K]

abbrev Store (K V : Type) [DecidableEq K] := Dictionary.Implementation K (K × V)
abbrev Policy (K : Type) (score : V → Nat) :=
  Scheduler (K × V) (fun a => score a.2)

variable (r : Routing K V E) (score : V → Nat)
    (store : Store K V) (policy : Policy K score)

def run := r.events.execute (fun k => (r.rules k).length) store policy
def output (k : K) := (store.lookup (r.run score store policy).state k).map Prod.snd

/-- Inputs with shared rules still pay once per available slot. -/
def volume := r.seeds.length + ∑ k, (r.rules k).length

def Measured (result : Priority.Worklist.Run store.State) : Prop :=
  result.pushes ≤ r.volume ∧ result.pops ≤ r.volume ∧
    result.charge ≤ (1 + 3 * Nat.log 2 (r.volume + 1)) * r.volume

variable {r score} {R : K → V → Prop}

/-- The same correctness proof applies to every admitted pair of components. -/
theorem Realizes.correct (h : r.Realizes score R) :
    Optimum R (fun x y => score x ≤ score y) (r.output score store policy) :=
  h.optimal (r.events.closed _ store policy r.fanout (r.ordered score h.inflationary))

/-- The heap backend adds its own resource guarantee to the result. -/
theorem Realizes.heap (h : r.Realizes score R) :
    Optimum R (fun x y => score x ≤ score y) (r.output score store (.heap _)) ∧
    r.Measured store (r.run score store (.heap _)) :=
  ⟨h.correct store _,r.events.heap_bound _ store _ r.fanout⟩

theorem Realizes.agree (h : r.Realizes score R)
    (unique : ∀ x y, score x ≤ score y → score y ≤ score x → x = y)
    (other : Store K V) (alt : Policy K score) :
    r.output score store policy = r.output score other alt :=
  Optimum.unique (h.correct store policy) (h.correct other alt) unique

end Engine.Routing
