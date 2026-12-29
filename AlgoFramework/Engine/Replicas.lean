import Engine.Interface
import Engine.ProductProtocol
import Engine.PartialBatch
import Engine.TraceAccounting
import Engine.ClientComposition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Indexed families of independent state machines. The author supplies
a single transition and a proof about one object. The representation
and construction of many objects belong to the supplier. -/
namespace Engine
namespace Interface
variable {P I O M : Type} {a : Interface P I O M}

/-- Request streams are a special client of any public interface. -/
def batch (a : Interface P I O M) : Client a.Accepts (List I × P) (List O) :=
  ⟨Component.batch⟩

/-- A fixed public rate and a local promise on requests suffice to
certify the complete stream. Setup is charged once. -/
theorem batch.uniform (valid : P → I → Prop) (rate : P → Nat)
    (legal : ∀ p i, valid p i → ∀ m, a.legal p m i ∧ a.fee p m i ≤ rate p) :
    a.batch.RunsFor (fun x => ∀ i ∈ x.1, valid x.2 i)
      (fun x => (a.spec x.2).accepts x.1)
      (fun x => a.build x.2 + (rate x.2 + 1) * x.1.length) := by
  rintro d ⟨K, h⟩
  refine ⟨K + 2, ?_⟩
  rintro x _ ⟨rfl, hx⟩
  have one := Protocol.Allowed.uniform (spec := a.spec x.2)
    (legal := a.legal x.2) (fee := fun m i => K * (a.fee x.2 m i + 1))
    (m := (a.spec x.2).initial) (xs := x.1)
    (fun _ => True) (K * (rate x.2 + 1)) trivial
    (fun m i _ hi => ⟨(legal _ i (hx i hi) m).1, Nat.mul_le_mul_left _
      (Nat.add_le_add_right (legal _ i (hx i hi) m).2 _)⟩)
    (fun _ _ _ _ _ _ _ => trivial)
  refine (h.batch (x := x) one).weaken (fun _ h => h) ?_
  dsimp only
  rw [Nat.mul_assoc, Nat.add_mul K 2, Nat.mul_add K, Nat.mul_one K]
  have hlen : x.1.length ≤ (rate x.2 + 1) * x.1.length := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [Nat.mul_add K, Nat.mul_add K, Nat.mul_one K]
  omega

end Interface

namespace Protocol
variable {I O V M : Type}

/-- The total stored in the finitely many objects touched by a conversation.
The key space need not itself be finite. -/
def balance {K : Type} [DecidableEq K] {R : Type*} [AddCommMonoid R]
    (xs : List (K × I)) (reserve : K → M → R) (state : K → M) :=
  ∑ j ∈ (xs.map Prod.fst).toFinset, reserve j (state j)

/-- Combine local accounts over arbitrary interleavings. The proof
preserves a separate invariant at each key and retains the final reserve. -/
theorem each_telescope {K : Type} [DecidableEq K] {s : K → Protocol I O M}
    {R : Type*} [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {xs : List (K × I)} {ys : List O} (h : (each s).accepts xs ys)
    (inv : K → M → Prop) (cost : O → R) (deposit : K × I → R) (receive : O → R)
    (reserve : K → M → R) (init : ∀ k, inv k (s k).initial)
    (pay : ∀ k i m o n, inv k m → (s k).step i m o n → inv k n ∧
      cost o + reserve k n ≤ deposit (k, i) + receive o + reserve k m) :
    ∃ n, (each s).TraceTo (each s).initial xs n ys ∧ (∀ k, inv k (n k)) ∧
      (ys.map cost).sum + balance xs reserve n ≤
        (xs.map deposit).sum + (ys.map receive).sum + balance xs reserve (each s).initial := by
  obtain ⟨n, trace⟩ := Trace.exists_traceTo h
  refine ⟨n, trace, trace.telescopeOn (fun t => ∀ k, inv k (t k))
    cost deposit receive (balance xs reserve) init ?_⟩
  rintro ⟨k, i⟩ hr m o _ ok ⟨next, hs, rfl⟩
  obtain ⟨hn, hp⟩ := pay k i (m k) o next (ok k) hs
  constructor
  · intro j
    by_cases hj : j = k
    · subst j
      simpa using hn
    · simpa [Function.update_of_ne hj] using ok j
  · let keys := (xs.map Prod.fst).toFinset
    have hk : k ∈ keys := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(k, i), hr, rfl⟩)
    have same : (∑ j ∈ keys.erase k, reserve j (Function.update m k next j)) =
        ∑ j ∈ keys.erase k, reserve j (m j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have old := Finset.sum_erase_add keys (fun j => reserve j (m j)) hk
    have new := Finset.sum_erase_add keys (fun j => reserve j (Function.update m k next j)) hk
    rw [same, Function.update_self] at new
    change cost o + balance xs reserve (Function.update m k next) ≤
      deposit (k, i) + receive o + balance xs reserve m
    unfold balance
    rw [← old, ← new, add_left_comm, add_left_comm (deposit _ + receive _)]
    exact IsOrderedAddMonoid.add_le_add_right _ _ hp _

/-- Lift any per-object account to arbitrary interleavings over an
unbounded key space. Only finitely many keys occur in a trace. -/
theorem each_account {K : Type} [DecidableEq K] {s : K → Protocol I O M}
    {xs : List (K × I)} {ys : List O} (h : (each s).accepts xs ys)
    (cost receive : O → Nat) (reserve : K → M → Nat)
    (zero : ∀ k, reserve k (s k).initial = 0)
    (pay : ∀ k i m o n, (s k).step i m o n →
      cost o + reserve k n ≤ receive o + reserve k m) :
    (ys.map cost).sum ≤ (ys.map receive).sum := by
  obtain ⟨n, _, _, le⟩ := each_telescope h (fun _ _ => True)
    cost (fun _ => 0) receive reserve (fun _ => trivial)
    (fun k i m o n _ hs => ⟨trivial, by simpa using pay k i m o n hs⟩)
  have upper := (Nat.le_add_right _ _).trans le
  simpa [balance, each, zero, List.map_const'] using upper

variable [Inhabited V]

/-- The public requirement for many independently evolving objects. -/
def replicas (f : V × I → V × O) : Interface Nat (Nat × I) O (Nat → V) where
  spec _ := each (fun _ => action default f)
  legal n _ req := req.1 < n
  build := id

def within (x : List (Nat × I) × Nat) := ∀ i ∈ x.1, i.1 < x.2

def volume (x : List (Nat × I) × Nat) := x.2 + x.1.length

/-- One local representation proof suffices, independently of capacity,
order of requests and the choice of a supplier for the collection. -/
theorem Refines.replicated {f : V × I → V × O} {spec : Protocol I O M}
    (h : (action default f).Refines spec) :
    (replicas f).batch.RunsFor within
      (fun x => (each (fun _ => spec)).accepts x.1) volume := by
  have batch := Interface.batch.uniform (a := replicas f)
    (fun n i => i.1 < n) (fun _ => 0) (fun _ _ hi _ => ⟨hi, le_rfl⟩)
  have sub := each_refines (fun _ : Nat => h)
  simp only [Nat.zero_add, Nat.one_mul] at batch
  refine Client.RunsFor.refine batch ?_
  intro x ys _ path
  exact sub.accepts path

end Protocol
end Engine
