import BlockFlow.Ipm.Nonlinear.Native.Hierarchy.GraphReplay
import BlockFlow.Impl.CMGGame.LocalPublicNodePrice

/-! # Sparse cost of the quantized hierarchy's actual native source

The original sparse level and prefix cost theorems are independent
of the original integral-flow problem. Specialize them directly to
the quantized split graph. The tape is moved through each level; its
physical encoding is paid separately and only once per graph call.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open Engine MachineKit.Control BlockFlow.Approx.Level BlockFlow.Impl.Hierarchy
open BlockFlow.Impl.Services BlockFlow.Impl.CMGGame BlockFlow.Impl.Level
open BlockFlow.MaxFlow.WordFlow.Installed
open GraphPreambleWords

/-- Public reserve for the exact rational hierarchy on quantized
scaled input. The extra term covers the input scale and dimensions. -/
def width (ell a : ℕ) : ℕ :=
  hierarchyWidthPolynomial (BlockFlow.Impl.Online.bound ell) (gameExponent a)
    (graphInputBits (inputDenom ell) ell) + 60*ell+1

attribute [local irreducible] hierarchyWidthPolynomial LocalNodeWords.region

-- Sketch: Public capacity scaling and computed control width have
-- explicit power caps at any larger symbolic reserve.
theorem adequate_at (n m B r ell S W : ℕ) (hn : n≤B) (hm : m≤B)
    (hz : 25*ell≤W) (hw : hierarchyWidthPolynomial B r (graphInputBits S ell) ≤ W) :
    ControlWords.Adequate (n,m,B,r,ell,S,2^W) := by
  refine ⟨hn,hm,?_,?_⟩
  · exact Nat.pow_le_pow_right (by decide) hz
  · exact Nat.pow_le_pow_right (by decide) hw

-- Sketch: The chosen width contains both allowances.
theorem adequate {n m : ℕ} (ell a : ℕ)
    (hn : n≤BlockFlow.Impl.Online.bound ell) (hm : m≤BlockFlow.Impl.Online.bound ell) :
    ControlWords.Adequate (n,m,BlockFlow.Impl.Online.bound ell,gameExponent a,ell,inputDenom ell,2^width ell a) :=
  adequate_at _ _ _ _ _ _ (width ell a) hn hm (by unfold width; omega) (by unfold width; omega)

-- Sketch: Apply the uniform local node coefficient, then the
-- generic sparse parent aggregation and adaptive hierarchy bound.
-- The preamble cost and prefix assembly are linear in the original
-- vertices because the split graph has at most two edges per vertex.
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem graph_price_at : ∃ K : ℕ, ∀ {n m : ℕ} (G : Digraph n m) (u : Fin m → ℕ) (ell a W : ℕ)
    (xs : List Nat) (i : ℕ),
    hierarchyWidthPolynomial (BlockFlow.Impl.Online.bound ell) (gameExponent a)
      (graphInputBits (inputDenom ell) ell) ≤ W →
    25*ell≤W →
    n≤BlockFlow.Impl.Online.bound ell → m≤BlockFlow.Impl.Online.bound ell → m≤2*n →
    (∀ e,u e≤BlockFlow.Impl.Online.bound ell+1) →
    graphRegion.plan.cost (graphInput G u (BlockFlow.Impl.Online.bound ell) a ell W xs i) ≤
      (n+1)*GraphMachine.rate W (K*(W+1)^5) := by
  obtain ⟨K,hK⟩ := LocalNodeWords.public_node_priced LocalNodeWords.packed_fair_replay
  refine ⟨K,?_⟩
  intro n m G u ell a W xs i hW hz hn hm hmn hu
  let B := BlockFlow.Impl.Online.bound ell
  let r := gameExponent a
  let S := inputDenom ell
  let q := graphInputBits S ell
  let A := K*(W+1)^5
  let c : Fin m → ℚ := fun e => (u e:ℚ)
  have h : ControlWords.Adequate (n,m,B,r,ell,S,2^W) :=
    adequate_at n m B r ell S W hn hm hz hW
  have hS : 0<S := by unfold S inputDenom; positivity
  have hS' : S≤2^q := (graphInputBits_bounds S ell).1
  change hierarchyWidthPolynomial B r q≤W at hW
  obtain ⟨hq,hL,hlog,hT,hr⟩ := GraphMachine.public_width hW
  have hdepth := (ControlWords.depth_bits_le B r q).trans hW
  have hp := GraphMachine.priced_levels_bounded G c xs LocalNodeWords.region LocalNodeWords.node_live
    LocalNodeWords.concrete_replay (hK B r ell S W hW) h hmn hL hdepth hS
    (fun e => by positivity) (integer_grid u ell hu)
  have ha := LocalNodeWords.concrete_replay.agrees G c h LocalNodeWords.node_live hS
    (fun e => by positivity) (integer_grid u ell hu)
  have hsteps := hierarchyStepsPlan_le B n m hn hm
  have hJ : (hierarchyStepsPlan n m B).value+1≤levelCountBound B := by unfold levelCountBound; omega
  have hncap : n≤2^W := ControlWords.vertices_cap h
  have hdriver := DriverWords.charge_le G c B r _ xs _
    (DriverWords.keeps_level LocalNodeWords.node_live) ha hp hJ hncap i
  have hj : levelCountBound B ≤ 2^W := hL.trans Nat.lt_two_pow_self.le
  have hlin := DriverWords.budget_linear hncap hj ((n+1)*WordController.linearCoefficient W A)
  have hsetup := source_work_le G u xs i h (show 2^(25*ell)≤2^q from hS') hS'
    (hn.trans ((Nat.le_succ B).trans (graphInputBits_bounds S ell).2))
    (hm.trans ((Nat.le_succ B).trans (graphInputBits_bounds S ell).2))
    (fun e => (hu e).trans (graphInputBits_bounds S ell).2)
  change work (sourceInput G B r ell S (2^W) u xs i) ≤
      14*W+2*q+56*logCount B+42*Nat.clog 2 (r+8)+2*roundBound B r+671+
         520*(n+m+1)*(q+1) at hsetup
  have hbase : 14*W+2*q+56*logCount B+42*Nat.clog 2 (r+8)+2*roundBound B r+671 ≤ 671*(W+1) := by omega
  have hsize : 520*(n+m+1)*(q+1) ≤ 1560*(n+1)*(W+1) := by
    calc
      _ ≤ 520*(3*(n+1))*(W+1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = _ := by ring
  have hset : 1+work (graphInput G u B a ell W xs i) ≤ (n+1)*(3000*(W+1)) := by
    change 1+work (sourceInput G B r ell S (2^W) u xs i) ≤ _
    have hsmall := Nat.le_mul_of_pos_left (671*(W+1)) (show 0<n+1 by omega)
    calc
      _ ≤ 1+671*(W+1)+1560*(n+1)*(W+1) := by omega
      _ ≤ (n+1)*(3000*(W+1)) := by
        have h1 : 1 ≤ (n+1)*(W+1) := Nat.mul_pos (by omega) (by omega)
        have h2 : 671*(W+1) ≤ 671*((n+1)*(W+1)) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        calc
          _ ≤ 1+671*((n+1)*(W+1))+1560*((n+1)*(W+1)) := by
            rw [Nat.mul_assoc 1560]; omega
          _ ≤ 3000*((n+1)*(W+1)) := by omega
          _ = _ := by ring
  have hd : DriverWords.charge (WordController.region LocalNodeWords.region LocalNodeWords.node_live).plan
      (DriverWords.input G c B (ControlWords.sourceControl (n,m,B,r,ell,S,2^W)) xs (2^W) i) ≤
        (n+1)*(DriverWords.assembly W W + W*WordController.linearCoefficient W A) := by
    refine hdriver.trans (hlin.trans ?_)
    have has : DriverWords.assembly W (levelCountBound B)≤DriverWords.assembly W W := by
      unfold DriverWords.assembly
      gcongr
    calc
      _ ≤ (n+1)*DriverWords.assembly W W+W*((n+1)*WordController.linearCoefficient W A) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ has) (Nat.mul_le_mul_right _ hL)
      _ = _ := by ring
  have hf : GraphMachine.fits (graphInput G u B a ell W xs i) := ⟨hn,hm⟩
  unfold BlockFlow.MaxFlow.WordFlow.Installed.graphRegion
  rw [GraphMachine.price,GraphMachine.charge,if_pos hf]
  change 1+(work (graphInput G u B a ell W xs i)+_) ≤ _
  rw [graphInput,GraphPreambleWords.output_source G u xs i h,scaled_integer u ell]
  change 1+(work (graphInput G u B a ell W xs i)+_) ≤ (n+1)*GraphMachine.rate W A
  unfold GraphMachine.rate GraphMachine.coefficient GraphMachine.overhead
  rw [← Nat.add_assoc]
  exact (Nat.add_le_add hset hd).trans_eq (by ring)

-- Sketch: Substitute the publicly computed reserve into the
-- uniform sparse price theorem.
theorem graph_price : ∃ K : ℕ, ∀ {n m : ℕ} (G : Digraph n m) (u : Fin m → ℕ) (ell a : ℕ)
    (xs : List Nat) (i : ℕ),
    n≤BlockFlow.Impl.Online.bound ell → m≤BlockFlow.Impl.Online.bound ell → m≤2*n →
    (∀ e,u e≤BlockFlow.Impl.Online.bound ell+1) →
    graphRegion.plan.cost (graphInput G u (BlockFlow.Impl.Online.bound ell) a ell (width ell a) xs i) ≤
      (n+1)*GraphMachine.rate (width ell a) (K*(width ell a+1)^5) := by
  obtain ⟨K,hK⟩ := graph_price_at
  refine ⟨K,fun G u ell a xs i hn hm hmn hu => hK G u ell a _ xs i ?_ ?_ hn hm hmn hu⟩
  · unfold width; omega
  · unfold width; omega

end BlockFlow.Ipm.Nonlinear.Native.Hierarchy
