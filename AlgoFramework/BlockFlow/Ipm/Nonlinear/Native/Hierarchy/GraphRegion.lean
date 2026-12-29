import BlockFlow.MaxFlow.Bridge.WordInstalled
import MachineKit.RealExpanded.Invoke

/-! # Invoke the installed sparse integer-capacity hierarchy on real RAM

Reuse the actual max-flow hierarchy's compiled local games, parent
controller, and prefix assembly. The natural instruction graph is
expanded to exact real arithmetic, including the verified logarithmic
natural quotient loop. Natural packets are copied in and out by the
existing native interleaved arena adapter; external real payloads
are preserved across the call.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Hierarchy
open Engine MachineKit.Control MachineKit.RealExpanded MachineKit.Portable
open Formalgo Formalgo.Lib.IR
open BlockFlow.Impl.Hierarchy BlockFlow.MaxFlow.WordFlow.Installed

/-- The same compiled program used by the finite max-flow graph service. -/
noncomputable def graphProgram : Prog := graphRegion.code.program

-- Sketch: The installed region already proves its exact graph
-- output and encoded structural budget. Keep the same program.
theorem graphCertificate : Certificate graphProgram
    ⟨fun x y => y = graph x⟩ (total graphRegion.plan.cost) := by
  letI := graphRegion.growth
  exact graphRegion.code.certificate graphRegion.plan.correct

/-- Callable native real implementation, with dynamic packet descriptor. -/
noncomputable def graphCode (r : ℕ) : Engine.NativeReal.Code := invoke graphProgram r

-- Sketch: Invoke the reusable real packet adapter on the actual
-- hierarchy certificate. The entire input packet, graph and tape
-- window included, participates in the allocation and native price.
theorem graphCode_runs :
    ∃ K C : ℕ, ∀ (x : GraphPreambleWords.Input) (r B S D N : ℕ) (t : Engine.NativeReal.Memory),
      CallFrame r B S (Formalgo.Code.encode (Value:=Nat) x).length D N t →
      K*(total graphRegion.plan.cost x+1)≤N →
      (∀ j (hj : j<(Formalgo.Code.encode (Value:=Nat) x).length),
        t.read (S+j)=((Formalgo.Code.encode (Value:=Nat) x)[j]:ℝ)) →
      (∀ j,t.read (memAddr B j)=0 ∧ t.read (tapeAddr B j)=0) →
      ∃ (u : Engine.NativeReal.Memory) (k : ℕ),
        (graphCode r).Runs Engine.NativeReal.sem t u k ∧
        k≤C*(total graphRegion.plan.cost x+1)*(Nat.clog 2 (inputMetric x+2)+1)+19*N+50 ∧
        (Formalgo.Code.encode (Value:=Nat) (graph x)).length≤N ∧
        (∀ j (hj : j<(Formalgo.Code.encode (Value:=Nat) (graph x)).length),
          u.read (D+j)=((Formalgo.Code.encode (Value:=Nat) (graph x))[j]:ℝ)) ∧
        (∀ j,u.read (memAddr B j)=0 ∧ u.read (tapeAddr B j)=0) ∧
        Engine.NativeReal.PreservesOutside t u (callCell B D N) ∧
        CallFrame r B S (Formalgo.Code.encode (Value:=Nat) x).length D N u := by
  obtain ⟨K,C,h⟩ := invoke_certificate graphCertificate
  refine ⟨K,C,?_⟩
  intro x r B S D N t hf hn hx hb
  obtain ⟨y,u,k,hy,hu,hk,hl,hout,hblank,hframe,hf'⟩ := h x r B S D N t hf hn hx hb
  subst y
  exact ⟨u,k,hu,hk,hl,hout,hblank,hframe,hf'⟩

end BlockFlow.Ipm.Nonlinear.Native.Hierarchy
