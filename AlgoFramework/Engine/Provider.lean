import Engine.Allowance
import Engine.Plan

/-! Interpretation is separate from the mathematical method. The provider
owns its state and can change representations between calls. The client
only ever receives a valid reply. -/
namespace Engine
variable {Q A S : Type} {R : Q → Type}

structure Provider (R : Q → Type) (S : Type) where
  setup : Plan S
  serve : ∀ q, S → Plan (R q × S)

namespace Provider

/-- Setup, local charges and stored credit belong to the implementation.
A single operation can consume more than its quoted price. -/
structure Pricing (d : Provider R S) where
  fee : Q → Nat
  credit : S → Nat
  reserve : Nat
  initial : credit d.setup.value ≤ reserve
  step : ∀ q s, (d.serve q s).spent + credit (d.serve q s).value.2 ≤ fee q + credit s

/-- One pass, retaining the private state between calls. -/
def run (d : Provider R S) : Method R A → S → Plan (A × S)
  | .done a, s => Plan.event 0 (a,s)
  | .call q k, s => (d.serve q s).bind fun r => run d (k r.1) r.2

def execute (d : Provider R S) (p : Method R A) : Plan A :=
  d.setup.bind fun s => (d.run p s).map Prod.fst

variable {d : Provider R S} {p : Method R A} {P : A → Prop}

theorem run_correct (d : Provider R S) (h : p.Ensures P) (s : S) :
    P (d.run p s).value.1 := by
  induction p generalizing s with
  | done => exact h
  | call q k ih =>
    let r := (d.serve q s).value
    exact ih r.1 (h r.1) r.2

theorem correct (d : Provider R S) (h : p.Ensures P) : P (d.execute p).value :=
  d.run_correct h _

/-- Threading state through a sequential client has exactly the same
semantics and work as running its two parts without repeating setup. -/
theorem run_bind {B : Type} (d : Provider R S) (p : Method R A) (k : A → Method R B) (s : S) :
    d.run (p >>= k) s = (d.run p s).bind (fun a => d.run (k a.1) a.2) := by
  induction p generalizing s with
  | done =>
    change d.run _ s = (Plan.event 0 (_,s)).bind _
    simp [Plan.bind,Plan.event]
    rfl
  | call q cont ih =>
    change (d.serve q s).bind (fun r => d.run (cont r.1 >>= k) r.2) =
      ((d.serve q s).bind fun r => d.run (cont r.1) r.2).bind _
    simp only [Plan.bind,ih,Nat.add_assoc]

namespace Pricing
variable (rates : d.Pricing)

/-- Credit telescopes along any adaptive execution. The cost on return can
also depend on the returned answer, via the given accounting relation. -/
theorem account {post : A → Nat → Prop} (h : p.Accounts rates.fee post) (s : S) :
    let r := d.run p s
    ∃ t, post r.value.1 t ∧ r.spent + rates.credit r.value.2 ≤ t + rates.credit s := by
  induction p generalizing s post with
  | done a => exact ⟨0,h,le_rfl⟩
  | call q k ih =>
    let r := d.serve q s
    obtain ⟨t,ok,le⟩ := ih r.value.1 (h r.value.1) r.value.2
    refine ⟨rates.fee q + t,ok,?_⟩
    have localCost := rates.step q s
    change r.spent + (d.run (k r.value.1) r.value.2).spent +
      rates.credit (d.run (k r.value.1) r.value.2).value.2 ≤ _ 
    dsimp only [r] at *
    omega

theorem bound {n : Nat} (h : p.Within rates.fee n) :
    (d.execute p).spent ≤ d.setup.budget + rates.reserve + n := by
  obtain ⟨t,le,used⟩ := rates.account (post := fun _ t => t ≤ n) h d.setup.value
  have setup := d.setup.bound
  have start := rates.initial
  change d.setup.spent + (d.run p d.setup.value).spent ≤ _
  omega

/-- Replace the dynamic sum by a bound on the input, with no change in
values, state updates or actual work. -/
def build {n : Nat} (h : p.Within rates.fee n) : Plan A :=
  let x := d.execute p
  ⟨x.value,x.spent,d.setup.budget + rates.reserve + n,rates.bound h⟩

theorem correct {n : Nat} (h : p.Within rates.fee n) (ok : p.Ensures P) :
    P (rates.build h).value := d.correct ok

end Pricing

/-- A service that needs no persistent state between calls. -/
def stateless (f : ∀ q, Plan (R q)) : Provider R Unit where
  setup := .event 0 ()
  serve q _ := (f q).map (·,())

def fixed (f : ∀ q, Plan (R q)) : (stateless f).Pricing where
  fee q := (f q).budget
  credit _ := 0
  reserve := 0
  initial := le_rfl
  step q _ := (f q).bound

end Provider
end Engine

namespace Engine.Provider
variable {Q : Type} {R : Q → Type}

/-- Store the completed index once. Its equality to the initial build is
a proof-only invariant and carries no extra copy of the index at runtime. -/
def shared (index : Plan (∀ q, Plan (R q))) :
    Provider R {read // read = index.value} where
  setup := ⟨⟨index.value,rfl⟩,index.spent,index.budget,index.bound⟩
  serve q stored := (stored.val q).map (·,stored)

def sharedPricing (index : Plan (∀ q, Plan (R q))) : (shared index).Pricing where
  fee q := (index.value q).budget
  credit _ := 0
  reserve := 0
  initial := le_rfl
  step q s := by
    rcases s with ⟨read,rfl⟩
    exact (index.value q).bound

end Engine.Provider

namespace Engine.Provider.Pricing
variable {Q A S : Type} {R : Q → Type} {d : Provider R S} {p : Method R A}

/-- Return an ordinary certified output and its resource bound in a single plan. -/
def deliver (rates : d.Pricing) {P : A → Prop} {n : Nat}
    (proof : p.Ensures P) (cost : p.Within rates.fee n) : Plan {a // P a} :=
  let result := rates.build cost
  ⟨⟨result.value, rates.correct cost proof⟩,result.spent,result.budget,result.bound⟩

@[simp] theorem deliver_budget (rates : d.Pricing) {P : A → Prop} {n : Nat}
    (proof : p.Ensures P) (cost : p.Within rates.fee n) :
    (rates.deliver proof cost).budget = d.setup.budget + rates.reserve + n := rfl

end Engine.Provider.Pricing
