import BlockFlow.Impl.Finite.StageWords.Controller.PublicCorrect
import BlockFlow.Impl.Finite.StageWords.Controller.SeedFlowCorrect
import BlockFlow.Impl.Finite.StageWords.BoundaryCorrect

/-! Complete primitive threshold setup from the retained
public original graph and shared scalar preparation.
The original graph is cloned once to give both the static
reduction and the actual doubled seed independent ownership.
The static upper bound array is retained for later exits. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Setup
open Engine Engine.Library Engine.FixedGrid MachineKit.Control

abbrev Input := Public.Output × ℕ

def ell (x : Input) := x.1.2.1
def H (x : Input) := x.1.2.2.1
def μ (x : Input) := x.1.2.2.2.1
def total (x : Input) := x.1.2.2.2.2.1
def staticInput (x : Input) : Static.Input :=
  (x.1.1,ell x,2*H x,μ x,total x,x.2)
def seedInput (x : Input) : SeedFlow.Input := (x.1.1,x.2)
def env (x : Input) := Static.output (staticInput x)
def pointInput (x : Input) : Seed.Input :=
  let e := env x
  let f := SeedFlow.output (seedInput x)
  ((ell x,H x,e.1.1.1,e.1.1.2.1),f.1,e.1.2.2.2.2.1,f.2)
def output (x : Input) : Boundary.Input := (env x,Seed.output (pointInput x))

def staticStage : Algorithm (fun x : Input => (env x,x)) :=
  (ClonePlan.plan Input).thenDo ((Static.plan.prepare staticInput).first Input)

abbrev SeedTail := Boundary.Env × ℕ
def seedStage : Algorithm (fun z : Boundary.Env × Input =>
    (SeedFlow.output (seedInput z.2),z.1,H z.2)) :=
  (SeedFlow.plan.first SeedTail).prepare (fun z : Boundary.Env × Input =>
    (seedInput z.2,z.1,H z.2))
abbrev SeedFrame := (List Parts × ℕ) × SeedTail

def copyUpperStage : Algorithm (fun z : SeedFrame => (z.2.1.1.2.2.2.2.1,z)) :=
  (ClonePlan.plan SeedFrame).map (fun z => (z.1.2.1.1.2.2.2.2.1,z.2))

/-- The original environment and completed raw initial point
remain simultaneously available, with explicit ownership. -/
def completeStage : Algorithm (fun z : List Parts × SeedFrame =>
    (z.2.2.1,Seed.output ((z.2.2.1.2.1,z.2.2.2,z.2.2.1.1.1.1,z.2.2.1.1.1.2.1),
      z.2.1.1,z.1,z.2.1.2))) :=
  ((Seed.plan.first Boundary.Env).prepare (fun z : List Parts × SeedFrame =>
    (((z.2.2.1.2.1,z.2.2.2,z.2.2.1.1.1.1,z.2.2.1.1.1.2.1),
      z.2.1.1,z.1,z.2.1.2),z.2.2.1))).map Prod.swap

def plan : Algorithm output :=
  ((staticStage.thenDo seedStage).thenDo copyUpperStage).thenDo completeStage

-- Sketch: Add both actual structural copy passes, the static
-- and seed-flow region work, and the four raw initial arrays.
def work (x : Input) :=
  ClonePlan.work x+Static.work (staticInput x)+SeedFlow.work (seedInput x)+
    ClonePlan.work (SeedFlow.output (seedInput x),env x,H x)+Seed.work (pointInput x)+5

end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Setup
