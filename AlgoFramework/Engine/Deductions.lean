import Engine.Optimum
import Engine.Pending
import Engine.Routing
import Engine.PartialMap

/-! Proof rules for building a table of optimal representatives.
The obligations are mathematical facts. Their arrangement, the choice
of which to discharge, and the time analysis belong to the client. -/
namespace Engine.Routing

variable {K V E : Type} (p : Routing K V E)

/-- The inductively generated relation, independently of any procedure
for calculating representatives. -/
def Derives (k : K) (v : V) : Prop := p.events.Generated (k, v)

variable {p}

theorem derive_seed {k : K} {v : V} (h : (k, v) ∈ p.seeds) : p.Derives k v :=
  .seed h

theorem Derives.apply {k : K} {v : V} {e : E}
    (h : p.Derives k v) (he : e ∈ p.rules k) :
    p.Derives (p.fire v e).1 (p.fire v e).2 :=
  .next h (List.mem_map.mpr ⟨e, he, rfl⟩)

/-- Induction on derivations, with both the value and key available. -/
theorem Derives.induct {k : K} {v : V} (h : p.Derives k v) (P : K → V → Prop)
    (seed : ∀ k v, (k, v) ∈ p.seeds → P k v)
    (extend : ∀ k v e, P k v → e ∈ p.rules k → P (p.fire v e).1 (p.fire v e).2) :
    P k v := by
  have all (x : K × V) (hx : p.events.Generated x) : P x.1 x.2 := by
    induction hx with
    | seed hs => exact seed _ _ hs
    | next _ hy ih =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact extend _ _ e ih he
  exact all _ h

/-- A domain predicate preserved by all derivations. Only rules at
admissible keys are constrained. -/
def Preserves (p : Routing K V E) (P : K → Prop) : Prop :=
  (∀ x ∈ p.seeds, P x.1) ∧ ∀ k, P k → ∀ v e, e ∈ p.rules k → P (p.fire v e).1

@[elab_without_expected_type]
theorem Preserves.key {P : K → Prop} (h : p.Preserves P) {k : K} {v : V}
    (derived : p.Derives k v) : P k :=
  derived.induct (fun i _ => P i) (fun i j hi => h.1 (i, j) hi)
    (fun i j e hi he => h.2 i hi j e he)

/-- The table stores values. The key is part of the mathematical
witness, so it need not be duplicated in storage. -/
def entries (m : K → Option V) (k : K) := (m k).map (k, ·)

def Pending (p : Routing K V E) (score : V → Nat) (m : K → Option V)
    (q : List (K × V)) : Prop :=
  p.events.Pending (fun x => score x.2) (entries m) q

namespace Pending
variable {score : V → Nat} {m : K → Option V} {x : K × V} {xs ys : List (K × V)}

theorem empty (p : Routing K V E) (score : V → Nat) :
    p.Pending score (fun _ => none) p.seeds :=
  Events.Pending.empty p.events _

theorem blank (p : Routing Nat V E) (score : V → Nat) (n : Nat) :
    p.Pending score (PartialMap.cells (List.replicate n none)) p.seeds := by
  rw [show PartialMap.cells (List.replicate n (none : Option V)) =
    fun _ => none from funext (PartialMap.cells_replicate_none n)]
  exact empty p score

theorem perm (h : p.Pending score m xs) (order : xs.Perm ys) : p.Pending score m ys :=
  p.events.pending_perm _ _ order h

theorem member (h : p.Pending score m xs) (hx : x ∈ xs) : p.Derives x.1 x.2 :=
  Events.Pending.generated h hx

theorem head (h : p.Pending score m (x :: xs)) : p.Derives x.1 x.2 :=
  h.member List.mem_cons_self

theorem discard (h : p.Pending score m (x :: xs)) (found : m x.1 ≠ none) :
    p.Pending score m xs :=
  Events.Pending.discard h (by simpa [events, entries] using found)

/-- Justify a new representative by showing that it is no more
expensive than any remaining obligation or any of its consequences. -/
theorem record [DecidableEq K] (h : p.Pending score m (x :: xs))
    (fresh : m x.1 = none) (low : ∀ y ∈ xs, score x.2 ≤ score y.2)
    (inc : ∀ e ∈ p.rules x.1, score x.2 ≤ score (p.fire x.2 e).2) :
    p.Pending score (Function.update m x.1 (some x.2))
      (xs ++ (p.rules x.1).map (p.fire x.2)) := by
  have inc' : ∀ y ∈ p.events.issue x, score x.2 ≤ score y.2 := by
    intro y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact inc e he
  have change : entries (Function.update m x.1 (some x.2)) =
      Function.update (entries m) (p.events.slot x) (some x) := by
    funext i
    by_cases hi : i = x.1
    · subst i
      simp [entries, events]
    · simp [entries, events, hi]
  unfold Pending
  rw [change]
  apply p.events.pending_perm _ _ List.perm_append_comm
  exact Events.Pending.admitFact h (by simp [entries, events, fresh]) low inc'

/-- A bounded table write implements the same logical extension. -/
theorem write {p : Routing Nat V E} {a : List (Option V)} {x : Nat × V}
    {xs : List (Nat × V)} (h : p.Pending score (PartialMap.cells a) (x :: xs))
    (inside : x.1 < a.length) (fresh : PartialMap.cells a x.1 = none)
    (low : ∀ y ∈ xs, score x.2 ≤ score y.2)
    (inc : ∀ e ∈ p.rules x.1, score x.2 ≤ score (p.fire x.2 e).2) :
    p.Pending score (PartialMap.cells (a.set x.1 (some x.2)))
      (xs ++ (p.rules x.1).map (p.fire x.2)) := by
  rw [PartialMap.cells_set_update _ _ _ inside]
  exact h.record fresh low inc

/-- At completion, compare any derivation with the stored witness by
transporting its last inference to a better premise. -/
theorem optimum (h : p.Pending score m []) (mono : p.Monotone score) :
    Optimum p.Derives (fun a b => score a ≤ score b) m := by
  have best := (p.events.pending_finish _ h).best (p.compatible score mono)
  have result := best.optimum (R := p.Derives) (score := score) rfl (fun _ _ => Iff.rfl)
  have read : (fun k => (entries m k).map Prod.snd) = m := by
    funext k
    cases hk : m k <;> simp [entries, hk]
  rwa [read] at result

/-- Specializing to the natural order leaves only inequalities between
the values themselves in the monotonicity obligation. -/
theorem minimum {p : Routing K Nat E} {m : K → Option Nat} (h : p.Pending id m [])
    (mono : ∀ a b e, a ≤ b → (p.fire a e).1 = (p.fire b e).1 ∧
      (p.fire a e).2 ≤ (p.fire b e).2) :
    Optimum p.Derives (· ≤ ·) m :=
  h.optimum mono

theorem optimumOf {R : K → V → Prop} (h : p.Pending score m [])
    (mono : p.Monotone score) (model : ∀ k v, p.Derives k v ↔ R k v) :
    Optimum R (fun a b => score a ≤ score b) m := by
  rw [← show p.Derives = R from funext fun k => funext fun v => propext (model k v)]
  exact h.optimum mono

end Pending
end Engine.Routing
