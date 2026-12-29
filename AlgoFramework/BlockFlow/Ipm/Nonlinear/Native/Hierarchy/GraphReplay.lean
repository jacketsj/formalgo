import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.GraphRegion
import BlockFlow.Impl.CMGGame.LocalPublicFair
import BlockFlow.Impl.Hierarchy.GraphPreambleExact

/-! # Exact replay at the integer-capacity graph boundary

The original graph preamble scales a supplied common-grid vector by
its public dyadic factor. Pass the quantized capacities as natural
numerators with this same factor as denominator, so its produced
rational capacities are exactly the desired integers. Its existing
node replay, including all unsuccessful game paths, yields the final
family and precise sign cursor.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open Engine BlockFlow.Gen BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Services BlockFlow.Impl.CMGGame BlockFlow.Impl.Level
open BlockFlow.Impl.Sampling BlockFlow.MaxFlow.WordFlow.Installed

variable {n m : ℕ} (G : Digraph n m)

/-- The preamble's common denominator cancels its public scale. -/
def inputDenom (ell : ℕ) : ℕ := 2^(25*ell)

-- Sketch: The denominator is a positive integer power of two.
theorem scaled_integer (u : Fin m → ℕ) (ell : ℕ) :
    (fun e => (2:ℚ)^(25*ell)*((u e:ℚ)/(inputDenom ell:ℚ))) = fun e => (u e:ℚ) := by
  funext e
  unfold inputDenom
  push_cast
  have h : (2:ℚ)^(25*ell) ≠ 0 := by positivity
  field_simp

/-- Portable graph request of a quantized scaled capacity vector. -/
def graphInput (u : Fin m → ℕ) (B a ell W : ℕ) (xs : List Nat) (i : ℕ) : GraphPreambleWords.Input :=
  GraphPreambleWords.sourceInput G B (gameExponent a) ell (inputDenom ell) (2^W) u xs i

-- Sketch: Positive absolute capacity bounds imply the integer
-- grid certificate directly, since all reduced denominators are one.
theorem integer_grid (u : Fin m → ℕ) (ell : ℕ) (h : ∀ e,u e≤BlockFlow.Impl.Online.bound ell+1) :
    ∀ e, GridBound (inputDenom ell) (2^(graphInputBits (inputDenom ell) ell)) (u e:ℚ) := by
  intro e
  refine ⟨Denom.natCast _ _,?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (h e).trans (graphInputBits_bounds (inputDenom ell) ell).2

-- Sketch: Substitute exact public controls and cancel the input
-- scale, then apply the concrete local-node replay to every prefix.
theorem graph_replay (u : Fin m → ℕ) (ell a W : ℕ) (xs : List Nat) (i : ℕ)
    (h : ControlWords.Adequate (n,m,BlockFlow.Impl.Online.bound ell,gameExponent a,ell,inputDenom ell,2^W))
    (hu : ∀ e,u e≤BlockFlow.Impl.Online.bound ell+1) :
    ∃ f j, Replay.run xs (roundedBuilderRat G (fun e => (u e:ℚ)) (BlockFlow.Impl.Online.bound ell) a) i =
      (some (some f),j) ∧ graph (graphInput G u (BlockFlow.Impl.Online.bound ell) a ell W xs i) =
        (1,DriverWords.familyWords f,j) := by
  let B := BlockFlow.Impl.Online.bound ell
  let ctrl := ControlWords.sourceControl (n,m,B,gameExponent a,ell,inputDenom ell,2^W)
  have hpos : 0 < inputDenom ell := by unfold inputDenom; positivity
  have ha := LocalNodeWords.concrete_replay.agrees G (fun e => (u e:ℚ)) h LocalNodeWords.node_live hpos
    (fun _ => by positivity) (integer_grid u ell hu)
  obtain ⟨f,j,hr,hh⟩ := DriverWords.exact_output G (fun e => (u e:ℚ)) B a ctrl xs
    (DriverWords.keeps_level LocalNodeWords.node_live) ha (ControlWords.vertices_cap h) i
  refine ⟨f,j,hr,?_⟩
  unfold graph graphInput GraphMachine.output
  have hf : GraphMachine.fits (GraphPreambleWords.sourceInput G B (gameExponent a) ell (inputDenom ell) (2^W) u xs i) :=
    ⟨h.vertices,h.edges⟩
  rw [if_pos hf,GraphPreambleWords.output_source G u xs i h,scaled_integer u ell]
  exact hh

end BlockFlow.Ipm.Nonlinear.Native.Hierarchy
