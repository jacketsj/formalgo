import BlockFlow.Impl.Finite.StageWords.Controller.TrimCorrect
import BlockFlow.Impl.Settings.FractionWords
import Engine.FixedGridInteger

/-! Starting finite cursor on flat primitive arrays. This region
reads the doubled integral seed and its stored upper bounds
and writes the three scaled primal families, the signed zero
price array, and the two exact reciprocal stage arrays. -/

namespace BlockFlow.Impl.Finite.Outer.StageWords.Seed
open Engine Engine.Library Engine.FixedGrid BlockFlow.Impl.Settings MachineKit.Control

/-- Public bit count, half-grid, vertex/edge count, seed and
upper words, doubled objective. -/
abbrev Input := (ℕ × ℕ × ℕ × ℕ) × List Parts × List Parts × ℕ

def ell (x : Input) := x.1.1
def H (x : Input) := x.1.2.1
def n (x : Input) := x.1.2.2.1
def m (x : Input) := x.1.2.2.2
def positive (a : Parts) := a.1-a.2
def flow (x : Input) (e : ℕ) := positive (Coordinates.read x.2.1 e)
def slack (x : Input) (e : ℕ) :=
  positive (FixedGrid.sub (FixedGrid.scale 2 (Coordinates.read x.2.2.1 e)) (Coordinates.read x.2.1 e))
def primalEntry (x : Input) (i : ℕ) : ℕ :=
  if i < m x then H x*flow x i
  else if i < 2*m x then H x*slack x (i-m x)
  else H x*flow x (i-2*m x)
def primal (x : Input) := (List.range (3*m x)).map (primalEntry x)
def prices (x : Input) : List Parts := List.replicate (n x+2*m x) (0,0)
def flowPenalty (x : Input) := (List.range (m x)).map
  (fun e => NatFraction.div (2,1) (flow x e,1))
def slackPenalty (x : Input) := (List.range (m x)).map
  (fun e => NatFraction.div (2,1) (slack x e,1))
def tau (x : Input) : FractionWords := (1,5*(2+x.2.2.2))

def output (x : Input) : Cursor :=
  ((0,0,169*ell x),(primal x,prices x),(tau x,flowPenalty x,slackPenalty x))

/-- Four actual bounded fills with independent output ownership. -/
def primalPlan : Algorithm (fun x : Input => (x,primal x)) :=
  Algorithm.fillRows (fun x : Input => 3*m x) primalEntry
abbrev PrimalFrame := Input × List ℕ
def pricesPlan : Algorithm (fun z : PrimalFrame => (z,prices z.1)) :=
  Algorithm.appendRows (fun z : PrimalFrame => n z.1+2*m z.1) (fun _ => (0,0))
abbrev PriceFrame := PrimalFrame × List Parts
def flowPlan : Algorithm (fun z : PriceFrame => (z,flowPenalty z.1.1)) :=
  Algorithm.fillRows (fun z : PriceFrame => m z.1.1)
    (fun z e => NatFraction.div (2,1) (flow z.1.1 e,1))
abbrev FlowFrame := PriceFrame × List FractionWords
def slackPlan : Algorithm (fun z : FlowFrame => (z,slackPenalty z.1.1.1)) :=
  Algorithm.fillRows (fun z : FlowFrame => m z.1.1.1)
    (fun z e => NatFraction.div (2,1) (slack z.1.1.1 e,1))

def plan : Algorithm output :=
  (((primalPlan.thenDo pricesPlan).thenDo flowPlan).thenDo slackPlan).map
    (fun z : FlowFrame × List FractionWords =>
       ((0,0,169*ell z.1.1.1.1),(z.1.1.1.2,z.1.1.2),(tau z.1.1.1.1,z.1.2,z.2)))

def work (x : Input) := 3*n x+21*m x+17

-- Sketch: Add the three finite index fills, the zero-price
-- allocation, and the final constant-size frame.
theorem plan_cost (x : Input) : plan.cost x ≤ work x := by
  change (3*m x+1+(2*(3*m x)+3))+(n x+2*m x+1+(2*(n x+2*m x)+3))+
    (m x+1+(2*m x+3))+(m x+1+(2*m x+3))+1 ≤ _
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct.bound plan_cost

instance : Growth work := by unfold work n m; infer_instance

build_word compiled from solves

/-- Exact source seed preparation using its already explicit
signed integral vectors. -/
def sourceInput {m : ℕ} (ell H : ℕ) (f U : Vector ℤ m) (C2 : ℕ) (n : ℕ) : Input :=
  ((ell,H,n,m),List.ofFn (fun e : Fin m => integerParts f[e.val]),
    List.ofFn (fun e : Fin m => integerParts U[e.val]),C2)

private theorem positive_eq (a : Parts) : positive a=(integer a).toNat := by
  simp [positive,integer,Int.toNat_sub]

-- Sketch: Read each original signed integer word and subtract
-- its negative part, exactly as source Int.toNat.
theorem source_flow {m : ℕ} (ell H : ℕ) (f U : Vector ℤ m) (C2 n : ℕ) (e : Fin m) :
    flow (sourceInput ell H f U C2 n) e.val=f[e.val].toNat := by
  rw [flow,positive_eq]
  simp [sourceInput,Coordinates.read,e.isLt,integer_integerParts]

-- Sketch: Signed doubled upper bound minus the source starting
-- flow has the exact same positive part.
theorem source_slack {m : ℕ} (ell H : ℕ) (f U : Vector ℤ m) (C2 n : ℕ) (e : Fin m) :
    slack (sourceInput ell H f U C2 n) e.val=(2*U[e.val]-f[e.val]).toNat := by
  rw [slack,positive_eq,integer_sub,integer_scale]
  simp [sourceInput,Coordinates.read,e.isLt,integer_integerParts]

end BlockFlow.Impl.Finite.Outer.StageWords.Seed
