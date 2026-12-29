import BlockFlow.Impl.CMGGame.LocalSetupWords
import BlockFlow.Impl.PackedGraph.ParentMaterializeWords
import BlockFlow.Impl.Hierarchy.MemberSource

/-! # Hierarchy driver boundary

The graph, public level controls and indexed random tape remain
resident across all levels. Only the top labels and the row
memberships depend on the accumulated prefix.
-/

namespace BlockFlow.Impl.Hierarchy.DriverWords
open Engine Engine.Library Engine.RationalWords BlockFlow.Gen.IncidentPack
open SuffixWords (Head Table)

abbrev Control := CMGGame.LocalSetupWords.Control
abbrev Graph := Nat × Nat × Table × List Nat × List (Nat × Nat) × List Words
abbrev Context := Control × Graph × List Nat × Nat
abbrev Input := Nat × Nat × Context
abbrev Output := Nat × Table × Nat
abbrev LevelInput := Control × NaturalPackedParent.Static × List Nat × Nat
abbrev LevelOutput := LevelInput × List Nat × Nat
abbrev Call := LevelInput → LevelOutput

variable {N M : ℕ}

def graph (G : Digraph N M) (a : Fin M → ℚ) : Graph :=
  (N,M,NaturalIncidence.Directed.output (NaturalIncidence.Directed.finiteInput G.tail G.head),
    List.ofFn (fun e => (G.tail e).val),List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),
    List.ofFn (encode ∘ a))

def attach (g : Graph) (u : Nat) (top : List Nat) (members : Table) :
    NaturalPackedParent.Static :=
  (g.1,g.2.1,u,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2,top,members)

def request (ctx : Context) (z : MemberWords.Output) : LevelInput :=
  (ctx.1,attach ctx.2.1 z.2.1 z.2.2.1 z.2.2.2,ctx.2.2)

def erase (x : LevelInput) : Context :=
  let g := x.2.1
  (x.1,(g.1,g.2.1,g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.1),x.2.2)

theorem erase_request (ctx : Context) (z : MemberWords.Output) :
    erase (request ctx z) = ctx := rfl

theorem request_eq (G : Digraph N M) (a : Fin M → ℚ) (s : PrefixData N)
    (ctrl : Control) (xs : List Nat) (i c : Nat) (hc : FrameWords.Bounded c s) :
    let d := (refinementDataPlan s).value.input (Incidence.make G) a
    request (ctrl,graph G a,xs,i) (MemberWords.output (SuffixWords.input s c)) =
      (ctrl,PackedGraph.ParentWords.staticWords G d.top d.capacity d.members,xs,i) := by
  intro d
  rw [MemberWords.exact_output s c hc (Incidence.make G) a]
  rfl

end BlockFlow.Impl.Hierarchy.DriverWords
