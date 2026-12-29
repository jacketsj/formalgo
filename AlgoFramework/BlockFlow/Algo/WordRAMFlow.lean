import BlockFlow.MaxFlow.Bridge.WordParentPrice
import BlockFlow.MaxFlow.Bridge.WordReliability
import BlockFlow.Impl.CMGGame.LocalPublicNodePrice

/-! # Exact integral maximum flow on a timed word RAM

The algorithm operates on a sparse graph, a public configuration
with a width reserve, and a finite tape of independent fair bits.
The common polynomial in the input bit length bounds word width,
time per edge and digits per edge, including all rejection paths.
The result is read from the halted machine itself.
-/
namespace BlockFlow.MaxFlow.WordFlow.Installed

open BlockFlow.Impl.CMGGame

-- Sketch: The uniform local fee covers setup, every invoked
-- game round and the optional final repair on the compact graph.
theorem rate : UniformRate := by
  obtain ⟨K,h⟩ := LocalNodeWords.public_node_priced LocalNodeWords.packed_fair_replay
  exact ⟨K,5,h⟩

theorem priced (a : ℕ) : SearchPrice search a := by
  obtain ⟨A,hA,h⟩ := parent_prices rate a
  exact search_price LocalNodeWords.concrete_replay a (stepBill_linear a A hA)
    (priced_steps a A LocalNodeWords.concrete_replay h)

theorem certificate : Certified call :=
  certified LocalNodeWords.concrete_replay priced

end BlockFlow.MaxFlow.WordFlow.Installed

namespace BlockFlow.MaxFlow

/-- On funded inputs, one finite program has near-linear time,
polylogarithmic word width, and failure probability at most
`1/(m+1)^a`. Every answer is an integral maximum flow together
with a minimum cut of the same value on the original graph. -/
theorem word_ram_flow : WordFlow.NearLinear :=
  WordFlow.Installed.certificate.nearLinear

end BlockFlow.MaxFlow
