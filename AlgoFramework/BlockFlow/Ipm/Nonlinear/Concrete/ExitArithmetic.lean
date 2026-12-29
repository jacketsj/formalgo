import BlockFlow.Impl.Fair.MaxForest
import BlockFlow.Impl.Fair.ForestRouteCorrect
import BlockFlow.Impl.Fair.Remainder
import Engine.AllowancePost

/-! # Actual balanced exit arithmetic

Compute a capacity-respecting blend and the minimum of each
shifted flow and slack. Run the verified opaque-capacity maximum
forest constructor and its scalar postorder routing. The output
records the actual forest and correction along with the restored
flow and vertex prices. All arithmetic uses ordinary scalar
requests; the graph layout is supplied as stored endpoints. -/
namespace BlockFlow.Ipm.Nonlinear.Concrete
open Engine Engine.Library BlockFlow.Spec BlockFlow.Impl.Fair
open BlockFlow.Gen.ForestRoute BlockFlow.Gen.BinaryRounding

variable {V : Type} {n m : Nat}

structure ExitData (V : Type) (n m : Nat) where
  post : Charged (Postorder n m)
  correction : Charged (Vector V m)
  flow : Fin m→V
  price : Fin n→V

/-- One edge contributes its exact blend and forest weight. -/
def exitCellM (lower upper f s : V) : Method (OpRet V) (V×V) := do
  let cap : V ← Method.ask (R:=OpRet V) (.sub upper lower)
  let den : V ← Method.ask (R:=OpRet V) (.add f s)
  let num : V ← Method.ask (R:=OpRet V) (.mul cap f)
  let b : V ← Method.ask (R:=OpRet V) (.div num den)
  let small : Bool ← Method.ask (R:=OpRet V) (.le f s)
  pure (b,if small then f else s)

def exitCellsM [Inhabited V] (lower upper f s : Fin m→V) : Method (OpRet V) (Fin m→V×V) :=
  Method.gather (fun e=>exitCellM (lower e) (upper e) (f e) (s e))

def restoredM [Inhabited V] (lower blend : Fin m→V) (corr : Vector V m) : Method (OpRet V) (Fin m→V) :=
  Method.gather fun e=>do
    let q : V ← Method.ask (R:=OpRet V) (.add (blend e) (vectorFn corr e))
    Method.ask (R:=OpRet V) (.add q (lower e))

def pricesM [Inhabited V] (y : Fin n→V) (τ : V) : Method (OpRet V) (Fin n→V) :=
  Method.gather fun v=>Method.ask (R:=OpRet V) (.div (y v) τ)

def exitM [Inhabited V] (x : Euler.Input n m) (lower upper f s : Fin m→V)
    (demand y : Fin n→V) (τ : V) : Method (OpRet V) (ExitData V n m) := do
  let cells ← exitCellsM lower upper f s
  let blend := fun e=>(cells e).1
  let weights := fun e=>(cells e).2
  let post ← maxForestM x weights
  let shifted ← remainderM (storedGraph x) demand lower
  let rem ← remainderM (storedGraph x) shifted blend
  let corr ← scalarRouteM x post.value rem
  let finalFlow ← restoredM lower blend corr.value
  let prices ← pricesM y τ
  pure ⟨post,corr,finalFlow,prices⟩

-- Sketch: Subtract the bounds, add the primal pair, multiply,
-- divide and compare once. The result reuses selected scalars.
theorem exitCellM_within (lower upper f s : V) (hCost : Nat) :
    (exitCellM lower upper f s).Within (opFee hCost) 5 := by
  unfold exitCellM
  exact (Method.within_ask (R:=OpRet V) (.sub upper lower) (opFee hCost)).bind (m:=4) fun cap=>
    (Method.within_ask (R:=OpRet V) (.add f s) (opFee hCost)).bind (m:=3) fun den=>
    (Method.within_ask (R:=OpRet V) (.mul cap f) (opFee hCost)).bind (m:=2) fun num=>
    (Method.within_ask (R:=OpRet V) (.div num den) (opFee hCost)).bind (m:=1) fun b=>
    (Method.within_ask (R:=OpRet V) (.le f s) (opFee hCost)).bind (m:=0) fun _=>Method.within_pure _ _

theorem exitCellsM_within [Inhabited V] (lower upper f s : Fin m→V) (hCost : Nat) :
    (exitCellsM lower upper f s).Within (opFee hCost) (m*5) :=
  gather_within (fun e=>exitCellM_within (lower e) (upper e) (f e) (s e) hCost)

theorem restoredM_within [Inhabited V] (lower blend : Fin m→V) (corr : Vector V m) (hCost : Nat) :
    (restoredM lower blend corr).Within (opFee hCost) (m*2) := by
  unfold restoredM
  apply gather_within
  intro e
  exact (Method.within_ask (R:=OpRet V) (.add (blend e) (vectorFn corr e)) (opFee hCost)).bind
    fun q=>Method.within_ask (R:=OpRet V) (.add q (lower e)) (opFee hCost)

theorem pricesM_within [Inhabited V] (y : Fin n→V) (τ : V) (hCost : Nat) :
    (pricesM y τ).Within (opFee hCost) n := by
  unfold pricesM
  simpa using (gather_within (b:=1) (hCost:=hCost) fun v=>Method.within_ask (R:=OpRet V) (.div (y v) τ) (opFee hCost))

/-- The entire exit uses one weighted sort and linear additional
scalar arithmetic, including both imbalance passes. -/
def exitFee (n m : Nat) := 3+11*m+5*n+m*Nat.clog 2 m

-- Sketch: Compose the existing charged maximum-forest scan,
-- remainders and route. The constructor returns a postorder of
-- length n on all replies, so the route fee is uniformly bounded.
theorem exitM_within [Inhabited V] (x : Euler.Input n m) (lower upper f s : Fin m→V)
    (demand y : Fin n→V) (τ : V) (hCost : Nat) :
    (exitM x lower upper f s demand y τ).Within (opFee hCost) (exitFee n m) := by
  unfold exitM exitFee
  refine ((exitCellsM_within lower upper f s hCost).bind
    (m:=m*Nat.clog 2 m+((1+2*m+n)+((1+2*m+n)+((1+2*n)+(m*2+n))))) ?_).mono (by omega)
  intro cells
  refine (maxForestM_within x (fun e=>(cells e).2) hCost).bind_ensures (maxForestM_length x _) ?_
  intro post hp
  refine (remainderM_within (storedGraph x) demand lower hCost).bind ?_
  intro shifted
  refine (remainderM_within (storedGraph x) shifted (fun e=>(cells e).1) hCost).bind ?_
  intro rem
  have hc := scalarRouteM_within x post.value rem hCost
  rw [hp] at hc
  refine hc.bind ?_
  intro corr
  refine (restoredM_within lower (fun e=>(cells e).1) corr.value hCost).bind ?_
  intro finalFlow
  exact (pricesM_within y τ hCost).bind (m:=0) fun _=>Method.within_pure _ _

end BlockFlow.Ipm.Nonlinear.Concrete
