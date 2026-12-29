import Engine.RationalEndpointPack
import Engine.RationalZipExact

/-!
# Vertex balances from separate endpoint and value columns

Pack one record per edge, preserving the graph and flow for reuse.
Fold the records into a fresh zero column. Overwrite a private
demand column by its difference with the computed inflow.
-/

namespace Engine.RationalWords.Balance

open EndpointPack

abbrev Saved := Source × Nat × List Words
abbrev Packed := EndpointFold.Input × Saved
abbrev Output := Source × ScatterFold.Acc

def packKeep (x : Source) := (pack x, x)

def arrange : Algorithm packKeep :=
  ((Algorithm.fillRows edgeCount record).thenDo
    (Algorithm.appendRows (fun z : Source × EndpointFold.Records => vertexCount z.1)
      (fun _ => zero))).map
    (fun z => (((z.1.1.1,edgeCount z.1.1,z.1.2),1,z.2),z.1.1))

def setup (x : Saved) : Packed := (pack x.1, x)

def prepare : Algorithm setup :=
  (arrange.first (Nat × List Words)).map (fun z => (z.1.1,z.1.2,z.2))

def scan (z : Packed) : Packed := (EndpointFold.output z.1,z.2)

def endpoint : Algorithm EndpointFold.output :=
  ⟨EndpointFold.controller,EndpointFold.work,EndpointFold.solves⟩

def traverse : Algorithm scan := endpoint.first Saved

def align (z : Packed) : ZipFold.Input × Source :=
  (((z.2.2.1,vertexCount z.2.1,2,z.1.2.2),z.1.2.1,z.2.2.2),z.2.1)

def finish (z : Packed) : Output := ((align z).2,(ZipFold.output (align z).1).2)

def subtract : Algorithm ZipFold.output := ⟨ZipFold.controller,ZipFold.work,ZipFold.solves⟩

def residual : Algorithm finish :=
  ((subtract.first Source).prepare align).map (fun z => (z.2,z.1.2))

def output (x : Saved) := finish (scan (setup x))

def plan : Algorithm output := (prepare.thenDo traverse).thenDo residual

def work (x : Saved) :=
  let m := edgeCount x.1
  let n := vertexCount x.1
  3*(m+n) + 2*m*(Guard.work (x.1.1,0,zero,zero)+4) +
    n*(Guard.work (x.2.1,0,zero,zero)+4) + 18

-- Sketch: Charge both allocation passes and count every guarded
-- update, including the second endpoint when the edge is a loop.
theorem plan_cost (x : Saved) : plan.cost x = work x := by
  let m := edgeCount x.1
  let n := vertexCount x.1
  change (m+1+(2*m+3)+(n+1+(2*n+3))+1+1 +
    (2*m*(Guard.work (x.1.1,0,zero,zero)+4)+3)) +
      (1+(n*(Guard.work (x.2.1,0,zero,zero)+4)+3)+1) = _
  unfold work
  dsimp only [m,n]
  omega

theorem solves : plan.kernel.Solves (fun x y => y = output x) work :=
  plan.correct.bound fun x => (plan_cost x).le

end Engine.RationalWords.Balance
