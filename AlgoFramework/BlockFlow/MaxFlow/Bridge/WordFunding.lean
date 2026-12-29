import BlockFlow.MaxFlow.Bridge.WordBudget

/-! # Uniform time and width from a charged search

The premises apply to the raw search on the actual normalized
graph and funded tape. The sparse time estimate and the word
width are kept separate so that only time receives a leading
factor for the number of edges.
-/
namespace BlockFlow.MaxFlow.WordFlow

open Engine MachineKit.Control Input.Resource
variable {call : Call}

noncomputable def funded (P : Input) (a : Nat) (xs : List (Fin 2)) :=
  input P a (2^reserve P a) xs

/-- Price only calls reached from public raw inputs. -/
def SearchPrice (r : VerifiedRegion call) (a : Nat) : Prop :=
  ∃ f, Linear f ∧ ∀ (P : Input) (xs : List (Fin 2)), xs.length = tapeLength P a →
    r.plan.cost (request (funded P a xs)) ≤ f P

/-- Original labels are paid once by sparse packing. -/
def labels (P : Input) := (P.n.log2+1)*(10*P.m+28)

theorem charged (r : VerifiedRegion call) (a : Nat) (hp : SearchPrice r a) :
    ∃ C d : Nat, ∀ (P : Input) (xs : List (Fin 2)), xs.length = tapeLength P a →
      boundaryCost P xs.length + r.plan.cost (request (funded P a xs)) ≤
        labels P + C*(P.m+1)*P.inputBits^d := by
  obtain ⟨f,hf,hr⟩ := hp
  have hz : Linear (fun P => 70*P.m+120) :=
    ⟨_,constant 120,fun P => by dsimp; omega⟩
  obtain ⟨C,d,h⟩ := ((hz.add (tape_linear a)).add hf).bound
  refine ⟨C,d,fun P xs hlen => ?_⟩
  have ht := hr P xs hlen
  have hu := h P
  unfold boundaryCost labels
  omega

theorem selector (a : Nat) :
    ∃ C d : Nat, ∀ P : Input, bits P a (reserve P a) (tapeLength P a) + 1 ≤
      P.n.log2+1 + C*P.inputBits^d := by
  obtain ⟨C,d,h⟩ := (width_small a).bound
  refine ⟨C*2^d,d,fun P => (width_le P a).trans (Nat.add_le_add le_rfl ?_)⟩
  have he : P.inputBits + 1 ≤ 2*P.inputBits := by unfold Input.inputBits; omega
  refine (h P).trans ?_
  rw [Nat.mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left he d)

end BlockFlow.MaxFlow.WordFlow
