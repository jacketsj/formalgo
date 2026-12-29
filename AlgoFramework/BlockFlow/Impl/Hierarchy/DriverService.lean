import BlockFlow.Impl.Hierarchy.DriverReplay
import BlockFlow.Impl.Services.RationalGraphSplitMeasure

/-! # Replay of the finite graph service

Erase both counters after the same external sign requests.
The adaptive sign replay law then identifies the original
unscaled graph request and the driver's final family.
-/

namespace BlockFlow.Impl.Hierarchy.DriverWords

open Engine BlockFlow.Gen BlockFlow.MaxFlow.Input BlockFlow.Impl.Services
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Sampling BlockFlow.Approx.Level BlockFlow.Ipm.Driver

variable {N M : ℕ} (G : Digraph N M) (w : Fin M → ℚ) (ell a : ℕ)
    (ctrl : Control) (xs : List Nat) {call : Call} {c : Nat}

def scale (ell : ℕ) (w : Fin M → ℚ) (e : Fin M) := (2 : ℚ)^(25*ell)*w e

def answer : Option (Family N) × ℕ → Output
  | (none,j) => (0,([],[]),j)
  | (some f,j) => (1,familyWords f,j)

def graphReplay (i : ℕ) :=
  answer (BinaryReplay.run xs (Level.Replay.digits (finiteGraphM G w ell a)) i)

-- Sketch: The dimension rejection never consults a sign.
theorem reject (i : Nat) (h : ¬ (N ≤ Online.bound ell ∧ M ≤ Online.bound ell)) :
    graphReplay G w ell a xs i = (0,([],[]),i) := by
  rw [graphReplay,finiteGraphM,if_neg h]
  rfl

theorem graph_exact (i : Nat) (h : N ≤ Online.bound ell ∧ M ≤ Online.bound ell)
    (hk : Keeps call)
    (ha : Agrees G (scale ell w) (Online.bound ell) (gameExponent (a+1)) ctrl call c)
    (hc : N ≤ c) :
    output call (input G (scale ell w) (Online.bound ell) ctrl xs c i) =
      graphReplay G w ell a xs i := by
  obtain ⟨f,j,hr,hm⟩ := exact_output G (scale ell w) (Online.bound ell)
    (a+1) ctrl xs hk ha hc i
  have he : BinaryReplay.run xs
      (Level.Replay.digits (finiteBuilder G (scale ell w) (Online.bound ell) (a+1))) i =
      (some (some f),j) := hr
  rw [hm,graphReplay,finiteGraphM,if_pos h]
  change _ = answer (BinaryReplay.run xs (Level.Replay.digits
    (finiteBuilder G (scale ell w) (Online.bound ell) (a+1) >>= fun y => pure y.join)) i)
  rw [Level.Replay.digits_bind,BinaryReplay.run_bind,he]
  rfl

-- Sketch: Eliminate metadata before serving the two kinds
-- of random requests, preserving the exact digit sequence.
theorem projected (P : BlockFlow.MaxFlow.Input) (G : Digraph (P.n+P.redEdges) (P.redEdges+P.redEdges))
    (w : Fin (P.redEdges+P.redEdges) → ℚ) :
    ((fun z : FiniteMeter _ => z.value) <$> ((P.finiteGraphCall G w ell a).link drawRandom)) =
      Level.Replay.digits (finiteGraphM G w ell a) := by
  rw [← finiteGraphSplitMeasuredM_value,Level.Replay.digits_map]
  unfold finiteGraphCall
  simp only [← bind_pure_comp,Method.link_bind,bind_assoc]
  rfl

end BlockFlow.Impl.Hierarchy.DriverWords
