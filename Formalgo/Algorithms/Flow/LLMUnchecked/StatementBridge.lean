import Formalgo.Core.Optimization
import Formalgo.Data.MultiDigraph
import Formalgo.Algorithms.Flow.LLMUnchecked.MaxFlow.Proof
import Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost.Proof

set_option linter.all false

/-! # Unified Las Vegas bridge from `Flow.LLMUnchecked` proofs to `Formalgo.Algorithms.Flow`

LLM-generated; not checked by a human.
-/

set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.Flow.LLMUnchecked

open Formalgo

theorem maxFlowBridge
    (spec : IOSpec MaxFlow.Codec.PubInput MaxFlow.Codec.PubOutput)
    (hspec : ∀ (x : MaxFlow.Codec.PubInput) output,
      let ⟨n, m, G, cap, s, t⟩ := x
      (G.IsFull → ∀ (hs : s < n) (ht : t < n), s ≠ t →
        ∃ f : Fin m → ℕ, output = ⟨m, f⟩ ∧
          ((∀ e : G.edgeSet, f e ≤ cap e) ∧
            ∀ v, v ≠ ⟨s, hs⟩ → v ≠ ⟨t, ht⟩ →
              G.inflow (fun e => f e) v = G.outflow (fun e => f e) v) ∧
          ∀ g : Fin m → ℕ,
            ((∀ e : G.edgeSet, g e ≤ cap e) ∧
              ∀ v, v ≠ ⟨s, hs⟩ → v ≠ ⟨t, ht⟩ →
                G.inflow (fun e => g e) v = G.outflow (fun e => g e) v) →
            G.netIn (fun e => (g e : ℤ)) ⟨t, ht⟩ ≤ G.netIn (fun e => (f e : ℤ)) ⟨t, ht⟩) →
      spec.valid x output) :
    ∃ K b : ℕ, TDWordRAM.withDivision.randomized.SolvableLasVegasWithin spec
      (fun ⟨n, m, _, cap, _⟩ =>
        let U := ⨆ e, cap e
        (K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ b : ℕ)) :=
  MaxFlow.maxFlowInNearLinearTime spec fun ⟨n, m, G, cap, s, t⟩ output h =>
    hspec ⟨n, m, G, cap, s, t⟩ output fun ⟨hV, hE⟩ hs ht hne => by
      classical
      obtain ⟨f, hout, hf, hmax⟩ := h hV hE hs ht hne
      have hnet : ∀ (g : Fin m → ℕ) (v : Fin n),
          G.netIn (fun e => (g e : ℤ)) v = MaxFlow.netIn' G g v := fun g v => by
        unfold MultiDigraph.netIn MultiDigraph.inflow MultiDigraph.outflow
          MultiDigraph.head MultiDigraph.tail MaxFlow.netIn'
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => by congr 1 <;> split_ifs <;> simp
      have hcons_iff : ∀ (g : Fin m → ℕ) (v : Fin n),
          G.inflow (fun e => g e) v = G.outflow (fun e => g e) v ↔
            MaxFlow.netIn' G g v = 0 := fun g v => by
        rw [← hnet g v, MultiDigraph.netIn, sub_eq_zero]
        unfold MultiDigraph.inflow MultiDigraph.outflow
        rw [← Nat.cast_inj (R := ℤ)]
        push_cast; rfl
      have hiff : ∀ g : Fin m → ℕ,
          ((∀ e : G.edgeSet, g e ≤ cap e) ∧
            ∀ v, v ≠ ⟨s, hs⟩ → v ≠ ⟨t, ht⟩ →
              G.inflow (fun e => g e) v = G.outflow (fun e => g e) v) ↔
            MaxFlow.Feasible' G cap ⟨s, hs⟩ ⟨t, ht⟩ g := fun g =>
        ⟨fun ⟨hb, hc⟩ => ⟨hb, fun v h1 h2 => (hcons_iff g v).mp (hc v h1 h2)⟩,
         fun ⟨hb, hc⟩ => ⟨hb, fun v h1 h2 => (hcons_iff g v).mpr (hc v h1 h2)⟩⟩
      refine ⟨f, hout, (hiff f).mpr hf, fun g hg => ?_⟩
      rw [hnet, hnet]
      exact hmax g ((hiff g).mp hg)

theorem exactMinCostBridge
    (spec : IOSpec ExactMinCost.Codec.PubInput ExactMinCost.Codec.PubOutput)
    (hspec : ∀ (x : ExactMinCost.Codec.PubInput) output,
      let ⟨_, m, G, cap, c, dem⟩ := x
      (G.IsFull →
        (output = none ∧ ¬ ∃ f : Fin m → ℕ,
          (∀ e : G.edgeSet, f e ≤ cap e) ∧ ∀ v, G.netIn (fun e => (f e : ℤ)) v = dem v) ∨
        ∃ f : Fin m → ℕ, output = some ⟨m, f⟩ ∧
          ((∀ e : G.edgeSet, f e ≤ cap e) ∧ ∀ v, G.netIn (fun e => (f e : ℤ)) v = dem v) ∧
          ∀ g : Fin m → ℕ,
            ((∀ e : G.edgeSet, g e ≤ cap e) ∧ ∀ v, G.netIn (fun e => (g e : ℤ)) v = dem v) →
            (open Classical in ∑ e : G.edgeSet, c e * f e) ≤
              (open Classical in ∑ e : G.edgeSet, c e * g e)) →
      spec.valid x output) :
    ∃ K b : ℕ, TDWordRAM.withDivision.randomized.SolvableLasVegasWithin spec
      (fun ⟨n, m, _, cap, cost, dem⟩ =>
        let U := max (⨆ e, cap e)
          (max (⨆ e, (cost e).natAbs) (⨆ v, (dem v).natAbs))
        (K * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ b : ℕ)) :=
  ExactMinCost.minCostFlowInNearLinearTime spec
    fun ⟨n, m, G, cap, c, dem⟩ output h =>
      hspec ⟨n, m, G, cap, c, dem⟩ output fun ⟨hV, hE⟩ => by
        classical
        have hnet : ∀ (g : Fin m → ℕ) (v : Fin n),
            G.netIn (fun e => (g e : ℤ)) v = ExactMinCost.netIn' G (fun i => (g i : ℤ)) v :=
          fun g v => by
            unfold MultiDigraph.netIn MultiDigraph.inflow MultiDigraph.outflow
              MultiDigraph.head MultiDigraph.tail ExactMinCost.netIn'
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun e _ => by congr 1 <;> split_ifs <;> simp
        have hiff : ∀ g : Fin m → ℕ,
            ((∀ e : G.edgeSet, g e ≤ cap e) ∧ ∀ v, G.netIn (fun e => (g e : ℤ)) v = dem v) ↔
              ExactMinCost.ExactFeasible' G cap dem g := fun g =>
          ⟨fun ⟨hb, hc⟩ => ⟨hb, fun v => (hnet g v) ▸ hc v⟩,
           fun ⟨hb, hc⟩ => ⟨hb, fun v => (hnet g v).symm ▸ hc v⟩⟩
        have hh := h hV hE
        rcases hh with ⟨rfl, hinf⟩ | ⟨f, rfl, hf, hopt⟩
        · left
          refine ⟨rfl, ?_⟩
          rintro ⟨g, hg⟩
          exact hinf ⟨g, (hiff g).mp hg⟩
        · right
          exact ⟨f, rfl, (hiff f).mpr hf, fun g hg => hopt g ((hiff g).mp hg)⟩

end Formalgo.Algorithms.Flow.LLMUnchecked
