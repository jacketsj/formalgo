import Engine.Provider

/-! Install subroutines under an existing interface. Each statement is
local to a boundary, so assembling a larger system preserves earlier proofs. -/
namespace Engine
variable {Q J S D A : Type} {R : Q → Type} {T : J → Type}

namespace Provider

/-- The adapter is a client of the inner service. It retains the service's
private state between *outer* requests, including after adaptive calls. -/
def install (d : Provider T S) (impl : Method.Reduction R T) : Provider R S where
  setup := d.setup
  serve q := d.run (impl q)

theorem run_install (d : Provider T S) (impl : Method.Reduction R T)
    (p : Method R A) (s : S) :
    (d.install impl).run p s = d.run (p.link impl) s := by
  induction p generalizing s with
  | done => rfl
  | call q k ih =>
    change (d.run (impl q) s).bind (fun r => (d.install impl).run (k r.1) r.2) =
      d.run (impl q >>= fun x => (k x).link impl) s
    simp only [run_bind,ih]

/-- Equality includes the result, observed work and dynamic budget. -/
theorem execute_install (d : Provider T S) (impl : Method.Reduction R T) (p : Method R A) :
    (d.install impl).execute p = d.execute (p.link impl) := by
  unfold execute
  simp only [run_install]
  rfl

def Pricing.install {d : Provider T S} (r : d.Pricing)
    (impl : Method.Reduction R T) (price : Q → Nat)
    (fits : ∀ q, (impl q).Within r.fee (price q)) : (d.install impl).Pricing where
  fee := price
  credit := r.credit
  reserve := r.reserve
  initial := r.initial
  step q s := by
    obtain ⟨t,le,used⟩ := r.account (post := fun _ t => t ≤ price q) (fits q) s
    exact used.trans (Nat.add_le_add_right le _)

end Provider

/-- Independent services can be requested by the same caller. -/
abbrev Both (R : Q → Type) (T : J → Type) : Q ⊕ J → Type := Sum.elim R T

def Method.left (p : Method R A) : Method (Both R T) A :=
  p.link fun q => Method.ask (.inl q)
def Method.right (p : Method T A) : Method (Both R T) A :=
  p.link fun j => Method.ask (.inr j)

theorem Method.Within.left {p : Method R A} {fee : Q → Nat} {n : Nat}
    (h : p.Within fee n) (other : J → Nat) :
    (p.left (T := T)).Within (Sum.elim fee other) n :=
  h.link _ fun q => within_ask (Sum.inl q) (Sum.elim fee other)

theorem Method.Within.right {p : Method T A} {fee : J → Nat} {n : Nat}
    (h : p.Within fee n) (other : Q → Nat) :
    (p.right (R := R)).Within (Sum.elim other fee) n :=
  h.link _ fun q => within_ask (Sum.inr q) (Sum.elim other fee)

namespace Provider
def pair (d : Provider R S) (e : Provider T D) : Provider (Both R T) (S × D) where
  setup := Plan.zipWith Prod.mk d.setup e.setup
  serve
    | .inl q, (s,t) => (d.serve q s).map fun r => (r.1,r.2,t)
    | .inr j, (s,t) => (e.serve j t).map fun r => (r.1,s,r.2)

def Pricing.pair {d : Provider R S} {e : Provider T D}
    (r : d.Pricing) (t : e.Pricing) : (d.pair e).Pricing where
  fee := Sum.elim r.fee t.fee
  credit st := r.credit st.1 + t.credit st.2
  reserve := r.reserve + t.reserve
  initial := Nat.add_le_add r.initial t.initial
  step
    | .inl q, (x,y) => by
      change (d.serve q x).spent + (r.credit (d.serve q x).value.2 + t.credit y) ≤
        r.fee q + (r.credit x + t.credit y)
      have := r.step q x
      omega
    | .inr j, (x,y) => by
      change (e.serve j y).spent + (r.credit x + t.credit (e.serve j y).value.2) ≤
        t.fee j + (r.credit x + t.credit y)
      have := t.step j y
      omega

end Provider
end Engine

namespace Engine.Provider
variable {Q S : Type} {R T : Q → Type}

/-- Change only the mathematical observation. Charge exactly the same
service calls. Any extra operation to be counted belongs in a reduction. -/
def map (d : Provider R S) (translate : ∀ q, R q → T q) : Provider T S :=
  d.install fun q => translate q <$> Method.ask q

def Pricing.map {d : Provider R S} (r : d.Pricing)
    (translate : ∀ q, R q → T q) : (d.map translate).Pricing :=
  r.install _ r.fee (fun q => (Method.within_ask q r.fee).map _)

end Engine.Provider
