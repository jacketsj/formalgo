import BlockFlow.Impl.Finite.StageWords.Controller.RefineRetryPlan

/-! Actual guarded header construction. Three bounded power
programs provide the grid, digit alphabet, and serializer
width. The width scan traverses the exact packed payload
before the rational-to-fixed-grid serializer executes. -/
set_option synthInstance.maxSize 16384
set_option synthInstance.maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid.Storage MachineKit.Control
open BlockFlow.Impl.Finite.Serialization BlockFlow.Impl.Settings BlockFlow.Ipm.Driver

abbrev GridFrame := ℕ × HeaderFrame
abbrev AlphabetFrame := ℕ × GridFrame
abbrev HeaderCapFrame := ℕ × AlphabetFrame

def gridStage : Algorithm (fun x : HeaderFrame => (solverGrid x.1,x)) :=
  (Library.cappedPowerPlan.first HeaderFrame).prepare (fun x : HeaderFrame =>
    (((106*cutDegree (a x.1.1.1)+3286)*ell x.1.1.1,C x.1.1.1),x))
def alphabetStage : Algorithm (fun z : GridFrame => (alphabet z.2.1,z)) :=
  (Library.cappedPowerPlan.first GridFrame).prepare (fun z : GridFrame =>
    ((bits z.2.1,C z.2.1.1.1),z))
def headerCapStage : Algorithm (fun z : AlphabetFrame => (headerCap z.2.2.1,z)) :=
  (Library.cappedPowerPlan.first AlphabetFrame).prepare (fun z : AlphabetFrame =>
    ((serializerWidth (a z.2.2.1.1.1) (ell z.2.2.1.1.1) (g z.2.2.1.1.1),C z.2.2.1.1.1),z))

def headerAssemble (z : HeaderCapFrame) : HeaderGuard.Input × SettingsFrame :=
  let x := z.2.2.2
  let t := x.1
  let k := cutDegree (a t.1.1)
  let e := ell t.1.1
  let N := z.2.2.1
  let p := t.2.1
  let y := t.2.2.1
  let c := t.2.2.2
  let sc : HeaderWords.Scalars := ((N,e,k,106*k+3286,max (N*N) z.2.1),
    (Words.mu p,Words.h p,Words.eta p),
    (Words.N y,Words.pCount y,Words.qCount y,Words.U y,Words.mass y,Words.lo y,Words.hi y),
    (c.1,c.2.1,c.2.2.1,c.2.2.2.2.1))
  (((sc,x.2),z.1),t)
def headerPrepare : Algorithm (fun x : HeaderFrame => ((headerInput x,headerCap x.1),x.1)) :=
  (((gridStage.thenDo alphabetStage).thenDo headerCapStage).map headerAssemble).congr (fun _ => rfl)

abbrev CheckedHeader := (PayloadHeader.Input × ℕ) × SettingsFrame

def headerCheck : Algorithm (fun x : HeaderFrame => ((headerInput x,HeaderGuard.ok (headerInput x,headerCap x.1)),x.1)) :=
  headerPrepare.thenDo (HeaderGuard.plan.first SettingsFrame)

def acceptedHeader : Algorithm (fun x : CheckedHeader => runRetry (x.2,PayloadHeader.build x.1.1)) :=
  (((PayloadHeader.plan.first SettingsFrame).prepare (fun z : CheckedHeader => (z.1.1,z.2))).map
    Prod.swap).thenDo runRetryPlan

def runHeaderPlan : Algorithm runHeader :=
  (headerCheck.thenDo (Algorithm.branch (fun x : CheckedHeader => x.1.2=1)
    acceptedHeader (Algorithm.act (fun z => failed z.2.1.1.2)))).congr (fun _ => rfl)

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
