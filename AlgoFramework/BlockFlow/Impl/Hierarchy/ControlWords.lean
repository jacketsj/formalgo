import BlockFlow.Impl.Hierarchy.DriverWords
import BlockFlow.Impl.Hierarchy.StepsWords
import BlockFlow.Impl.Hierarchy.GridWords
import BlockFlow.Impl.Level.CountsWords
import BlockFlow.Impl.Level.ConstantsWords
import BlockFlow.Impl.Level.EnvelopeCaps
import MachineKit.Retain
import MachineKit.VerifiedMoving
import Engine.Library.PublicPowerRegion

/-! Public numerical controls for the physical hierarchy driver.
Initial rational constants use prefix length one. Later levels
replace their two quality coefficients from the actual prefix. -/
namespace BlockFlow.Impl.Hierarchy.ControlWords

open Engine Engine.Library MachineKit.Control
open BlockFlow.Impl.Level BlockFlow.Impl.Fair.PairWords

/-- Graph dimensions, capacity envelope, game risk exponent,
scale exponent, common input denominator and global word cap. -/
abbrev Input := Nat × Nat × Nat × Nat × Nat × Nat × Nat
abbrev Output := Nat × Nat × DriverWords.Control

def n (x : Input) := x.1
def m (x : Input) := x.2.1
def B (x : Input) := x.2.2.1
def r (x : Input) := x.2.2.2.1
def ell (x : Input) := x.2.2.2.2.1
def S (x : Input) := x.2.2.2.2.2.1
def C (x : Input) := x.2.2.2.2.2.2
def inputBits (x : Input) := Nat.clog 2 (S x)+35*ell x+1
def stepsInput (x : Input) : StepsWords.Input := (n x,m x,B x)
def levelInput (x : Input) : CountsWords.Input := (n x,m x,B x,r x,C x)
def count (x : Input) := CountsWords.output (levelInput x)
def gridInput (x : Input) : GridWords.Input := (B x,r x,(count x).1,C x)
def constInput (x : Input) : ConstantsWords.Input := ((count x).1,(count x).2,1)
def envInput (x : Input) : EnvelopeWords.Input := (B x,r x,inputBits x)
def powersInput (x : Input) : EnvelopeCaps.Input := (EnvelopeWords.output (envInput x),C x)

abbrev QFrame := Input × Nat
abbrev StepsFrame := QFrame × Nat
abbrev Schedule := StepsFrame × CountsWords.Output

def qStage (x : Input) : QFrame := (x,inputBits x)
def qCore := ceilLogAlgorithm.bound (fun v => 2*v.log2+6) ceilLogAlgorithm_cost
def qPlan : Algorithm qStage :=
  ((qCore.first Input).prepare (fun x : Input => (S x,x))).map
    (fun z => (z.2,z.1+35*ell z.2+1))
def stepsStage (x : QFrame) : StepsFrame := (x,StepsWords.output (stepsInput x.1))
def stepsCore : Algorithm StepsWords.output := ⟨StepsWords.plan.kernel,StepsWords.work,StepsWords.solves⟩
def stepsPlan : Algorithm stepsStage :=
  ((stepsCore.first QFrame).prepare (fun x : QFrame => (stepsInput x.1,x))).map Prod.swap
def levelStage (x : StepsFrame) : Schedule := (x,CountsWords.output (levelInput x.1.1))
def levelCore : Algorithm CountsWords.output := ⟨CountsWords.plan.kernel,CountsWords.work,CountsWords.solves⟩
def levelPlan : Algorithm levelStage :=
  ((levelCore.first StepsFrame).prepare (fun x : StepsFrame => (levelInput x.1.1,x))).map Prod.swap

abbrev GridFrame := Schedule × Nat
abbrev ConstantsFrame := GridFrame × ConstantsWords.Output
abbrev EnvelopeFrame := ConstantsFrame × EnvelopeWords.Output
abbrev PowersFrame := ConstantsFrame × EnvelopeCaps.Output

def scheduleInput (z : Schedule) := z.1.1.1
def gridRequest (z : Schedule) : GridWords.Input :=
  (B (scheduleInput z),r (scheduleInput z),z.2.1,C (scheduleInput z))
def gridStage (z : Schedule) : GridFrame := (z,GridWords.output (gridRequest z))
def gridCore : Algorithm GridWords.output := ⟨GridWords.plan.kernel,GridWords.work,GridWords.solves⟩
def gridPlan : Algorithm gridStage :=
  ((gridCore.first Schedule).prepare (fun z : Schedule => (gridRequest z,z))).map Prod.swap

def constRequest (z : GridFrame) : ConstantsWords.Input := (z.1.2.1,z.1.2.2,1)
def constStage (z : GridFrame) : ConstantsFrame := (z,ConstantsWords.output (constRequest z))
def constPlan : Algorithm constStage :=
  ((ConstantsWords.plan.first GridFrame).prepare (fun z : GridFrame => (constRequest z,z))).map Prod.swap

def envRequest (z : ConstantsFrame) : EnvelopeWords.Input :=
  let x := scheduleInput z.1.1
  (B x,r x,z.1.1.1.1.2)
def envStage (z : ConstantsFrame) : EnvelopeFrame := (z,EnvelopeWords.output (envRequest z))
def envCore : Algorithm EnvelopeWords.output := ⟨EnvelopeWords.plan.kernel,EnvelopeWords.work,EnvelopeWords.solves⟩
def envPlan : Algorithm envStage :=
  ((envCore.first ConstantsFrame).prepare (fun z : ConstantsFrame => (envRequest z,z))).map Prod.swap

def powersRequest (z : EnvelopeFrame) : EnvelopeCaps.Input :=
  (z.2,C (scheduleInput z.1.1.1))
def powersStage (z : EnvelopeFrame) : PowersFrame := (z.1,EnvelopeCaps.output (powersRequest z))
def powersCore : Algorithm EnvelopeCaps.output := ⟨EnvelopeCaps.plan.kernel,EnvelopeCaps.work,EnvelopeCaps.solves⟩
def powersPlan : Algorithm powersStage :=
  ((powersCore.first ConstantsFrame).prepare (fun z : EnvelopeFrame => (powersRequest z,z.1))).map Prod.swap

def scaleRequest (z : PowersFrame) :=
  let x := scheduleInput z.1.1.1
  (25*ell x,C x)
def publish (z : Nat × PowersFrame) : Output :=
  let p := z.2.2
  let cfg := z.2.1
  let q := cfg.1.1
  let x := scheduleInput q
  let a := p.1
  (q.1.2,z.1,
    (S x,q.2.1,q.2.2,cfg.1.2,p.2.2.2.2,cfg.2,
      (a.1,a.2.1,a.2.2,p.2.1,p.2.2.1)))

def scaleStage (z : PowersFrame) : Output :=
  publish (cappedPower (scaleRequest z).1 (scaleRequest z).2,z)
def scalePlan : Algorithm scaleStage :=
  ((cappedPowerLogPlan.first PowersFrame).prepare (fun z : PowersFrame => (scaleRequest z,z))).map publish

def output (x : Input) : Output :=
  scaleStage (powersStage (envStage (constStage (gridStage (levelStage (stepsStage (qStage x)))))))
def plan : Algorithm output :=
  ((((((qPlan.thenDo stepsPlan).thenDo levelPlan).thenDo gridPlan).thenDo constPlan).thenDo
    envPlan).thenDo powersPlan).thenDo scalePlan

def work (x : Input) :=
  2*(S x).log2+StepsWords.work (stepsInput x)+CountsWords.work (levelInput x)+
    GridWords.work (gridInput x)+EnvelopeWords.work (envInput x)+
    EnvelopeCaps.work (powersInput x)+2*(C x).log2+30

theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  change 1+(2*(S x).log2+6)+1+(1+StepsWords.work (stepsInput x)+1)+
    (1+CountsWords.work (levelInput x)+1)+(1+GridWords.work (gridInput x)+1)+
    (1+3+1)+(1+EnvelopeWords.work (envInput x)+1)+
    (1+EnvelopeCaps.work (powersInput x)+1)+(1+cappedPowerLogPlan.cost (25*ell x,C x)+1) ≤ _
  rw [cappedPowerLogPlan_cost]
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work :=
  plan.correct.bound plan_cost

/-- Coarse polynomial solely for word sizing. The actual
metered work above retains every logarithmic subcall cost. -/
def sizing (x : Input) :=
  2000*(n x+m x+B x+r x+ell x+S x+C x+CountsWords.depthRatioWord (levelInput x)+
    138240*(2*(3*(n x+1)+3))*(C x)+3+1)

theorem work_le_sizing (x : Input) : work x ≤ sizing x := by
  have hT : (count x).1 ≤ 138240*(2*(3*(n x+1)+3))*C x+3 := by
    unfold count CountsWords.output CountsWords.finish CountsWords.log3 CountsWords.log2step
      CountsWords.log1 CountsWords.withRisk
    change max 3 (138240*(2*(3*Nat.clog 2 (n x+1)+3))*
      Nat.clog 2 (CountsWords.ratio (levelInput x))) ≤ _
    apply max_le (by omega)
    have h1 : Nat.clog 2 (n x+1) ≤ n x+1 :=
      Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have h2 : Nat.clog 2 (CountsWords.ratio (levelInput x)) ≤ C x :=
      (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (min_le_left _ _)
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 138240
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h1) 3))) h2).trans
      (Nat.le_add_right _ _)
  have h1 := Nat.log2_le_self (S x)
  have h2 := Nat.log2_le_self (CountsWords.depthRatioWord (levelInput x))
  have h3 := Nat.log2_le_self (n x+1)
  have h4 := Nat.log2_le_self (C x)
  have h5 := Nat.log2_le_self (r x+1)
  have h6 := Nat.log2_le_self (r x+8)
  have h7 := Nat.log2_le_self (B x+1)
  have h8 := Nat.log2_le_self ((count x).1+1)
  have h9 : (StepsWords.ratio (stepsInput x)).log2 ≤ CountsWords.depthRatioWord (levelInput x) :=
    Nat.log2_le_self _
  change 2*(S x).log2+(2*(StepsWords.ratio (stepsInput x)).log2+7)+
      (2*((r x+1).log2+(n x+1).log2+(C x).log2+
        (CountsWords.depthRatioWord (levelInput x)).log2)+40)+
      (2*(B x+1).log2+2*((count x).1+1).log2+2*(C x).log2+21)+
      (440+40*(B x+1).log2+40*(r x+8).log2+4)+
      (8*(C x).log2+58)+2*(C x).log2+30 ≤ _
  unfold sizing
  omega

-- Each retained certified subprogram carries a nested product layout.
set_option maxRecDepth 16000
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 4000000
set_option maxHeartbeats 12000000

instance : Growth work := by
  letI : Growth n := by unfold n; infer_instance
  letI : Growth m := by unfold m; infer_instance
  letI : Growth B := by unfold B; infer_instance
  letI : Growth r := by unfold r; infer_instance
  letI : Growth ell := by unfold ell; infer_instance
  letI : Growth S := by unfold S; infer_instance
  letI : Growth C := by unfold C; infer_instance
  letI : Growth (fun x : Input => CountsWords.depthRatioWord (levelInput x)) := by
    change Growth (fun x : Input => 2*n x*m x*(B x+1))
    infer_instance
  letI : Growth sizing := by unfold sizing; infer_instance
  exact Growth.of_le (g := sizing) work_le_sizing

noncomputable def qRegion : VerifiedRegion qStage :=
  (((verified_moving_action (fun x : Input => (S x,x))).thenDo
    (ceilLogRegion.first Input)).thenDo
      (verified_moving_action (fun z : Nat × Input => (z.2,z.1+35*ell z.2+1))))
noncomputable def stepsRegion : VerifiedRegion stepsStage :=
  (((verified_moving_action (fun x : QFrame => (stepsInput x.1,x))).thenDo
    ((VerifiedRegion.ofBound stepsCore StepsWords.code StepsWords.work (fun _ => le_rfl)).first QFrame)).thenDo
      (verified_moving_action((Prod.swap : Nat × QFrame → QFrame × Nat))))
noncomputable def levelRegion : VerifiedRegion levelStage :=
  (((verified_moving_action (fun x : StepsFrame => (levelInput x.1.1,x))).thenDo
    ((VerifiedRegion.ofBound levelCore CountsWords.code CountsWords.work (fun _ => le_rfl)).first StepsFrame)).thenDo
      (verified_moving_action((Prod.swap : CountsWords.Output × StepsFrame → StepsFrame × CountsWords.Output))))
noncomputable def gridRegion : VerifiedRegion gridStage :=
  (((verified_moving_action (fun z : Schedule => (gridRequest z,z))).thenDo
    ((VerifiedRegion.ofBound gridCore GridWords.code GridWords.work (fun _ => le_rfl)).first Schedule)).thenDo
      (verified_moving_action((Prod.swap : Nat × Schedule → Schedule × Nat))))
noncomputable def constRegion : VerifiedRegion constStage :=
  (((verified_moving_action (fun z : GridFrame => (constRequest z,z))).thenDo
    ((VerifiedRegion.ofBound ConstantsWords.plan ConstantsWords.code ConstantsWords.work (fun _ => le_rfl)).first GridFrame)).thenDo
      (verified_moving_action((Prod.swap : ConstantsWords.Output × GridFrame → GridFrame × ConstantsWords.Output))))
noncomputable def envRegion : VerifiedRegion envStage :=
  (((verified_moving_action (fun z : ConstantsFrame => (envRequest z,z))).thenDo
    ((VerifiedRegion.ofBound envCore EnvelopeWords.code EnvelopeWords.work (fun _ => le_rfl)).first ConstantsFrame)).thenDo
      (verified_moving_action((Prod.swap : EnvelopeWords.Output × ConstantsFrame → ConstantsFrame × EnvelopeWords.Output))))
noncomputable def powersRegion : VerifiedRegion powersStage :=
  (((verified_moving_action (fun z : EnvelopeFrame => (powersRequest z,z.1))).thenDo
    (EnvelopeCaps.region.first ConstantsFrame)).thenDo
      (verified_moving_action((Prod.swap : EnvelopeCaps.Output × ConstantsFrame → ConstantsFrame × EnvelopeCaps.Output))))
noncomputable def scaleRegion : VerifiedRegion scaleStage :=
  (((verified_moving_action (fun z : PowersFrame => (scaleRequest z,z))).thenDo
    (cappedDyadicRegion.first PowersFrame)).thenDo
      (verified_moving_action(publish)))

noncomputable def physicalRegion : VerifiedRegion output :=
  ((((((qRegion.thenDo stepsRegion).thenDo levelRegion).thenDo gridRegion).thenDo constRegion).thenDo
    envRegion).thenDo powersRegion).thenDo scaleRegion
noncomputable def code : Mobile plan.kernel physicalRegion.limit := physicalRegion.code

noncomputable def qTree : InvariantProgram qPlan.kernel := .infer _
noncomputable def stepsTree : InvariantProgram stepsPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.retain StepsWords.code StepsWords.tree QFrame)) (.infer _)
noncomputable def levelTree : InvariantProgram levelPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.retain CountsWords.code CountsWords.tree StepsFrame)) (.infer _)
noncomputable def gridTree : InvariantProgram gridPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.retain GridWords.code GridWords.tree Schedule)) (.infer _)
noncomputable def constTree : InvariantProgram constPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.retain ConstantsWords.code ConstantsWords.tree GridFrame)) (.infer _)
noncomputable def envTree : InvariantProgram envPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.retain EnvelopeWords.code EnvelopeWords.tree ConstantsFrame)) (.infer _)
noncomputable def powersTree : InvariantProgram powersPlan.kernel :=
  .thenDo (.thenDo (.infer _) (.retain EnvelopeCaps.code EnvelopeCaps.tree ConstantsFrame)) (.infer _)
noncomputable def scaleTree : InvariantProgram scalePlan.kernel := .infer _
noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.thenDo (.thenDo (.thenDo (.thenDo (.thenDo qTree stepsTree)
    levelTree) gridTree) constTree) envTree) powersTree) scaleTree
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

noncomputable def region : VerifiedRegion output :=
  VerifiedRegion.ofBound plan code work plan_cost

build_word compiled from (Mobile.certificate code solves)

end BlockFlow.Impl.Hierarchy.ControlWords
