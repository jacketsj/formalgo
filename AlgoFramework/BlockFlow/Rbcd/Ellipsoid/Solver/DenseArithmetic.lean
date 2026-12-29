import BlockFlow.Spec.EvalGather
import Engine.Library.Buckets

/-! # Opaque dense arithmetic for one central cut

The actual matrix update uses the shape (not its square-root
factor). One matrix-vector product supplies the entire rank-one
update. Every arithmetic operation is an OpRet request, including
the dot-product scans and both indexed result gathers. Exact square
root is supplied as a separate scalar submethod with its own fee. -/
namespace BlockFlow.Rbcd.Ellipsoid.Solver.Dense
open Engine BlockFlow.Spec

abbrev Vec (V : Type) (n : Nat) := Fin n → V
abbrev Mat (V : Type) (n : Nat) := Fin n → Fin n → V
abbrev Frame (V : Type) (n : Nat) := Vec V n × Mat V n

variable {V : Type} {n : Nat}

def dotStep (a b : Vec V n) (s : V) (i : Fin n) : Method (OpRet V) V := do
  let v ← Method.ask (R := OpRet V) (.mul (a i) (b i))
  Method.ask (R := OpRet V) (.add s v)

def dotM (zero : V) (a b : Vec V n) : Method (OpRet V) V :=
  (List.finRange n).foldlM (dotStep a b) zero

-- Sketch: Exactly one multiplication and one addition for each
-- visited coordinate.
theorem dotM_within (zero : V) (a b : Vec V n) (hCost : Nat) :
    (dotM zero a b).Within (opFee hCost) (2*n) := by
  unfold dotM
  refine (Method.Within.foldlM (fun _ => 2) ?_ _ _).mono ?_
  · intro s i
    exact (Method.within_ask (R := OpRet V) (.mul (a i) (b i)) (opFee hCost)).bind
      (fun v => Method.within_ask (R := OpRet V) (.add s v) (opFee hCost))
  · simp [List.map_const',Nat.mul_comm]

def matVecM [Inhabited V] (zero : V) (P : Mat V n) (a : Vec V n) :
    Method (OpRet V) (Vec V n) :=
  Method.gather (fun i => dotM zero (P i) a)

theorem matVecM_within [Inhabited V] (zero : V) (P : Mat V n) (a : Vec V n) (hCost : Nat) :
    (matVecM zero P a).Within (opFee hCost) (n*(2*n)) :=
  gather_within (fun i => dotM_within zero (P i) a hCost)

structure Coeff (V : Type) where
  centerDen : V
  rankCoeff : V
  shapeScale : V

/-- The public numerical constants depend only on dimension.
The square root call remains visible and independently priced. -/
def coeffM (root : V → Method (OpRet V) V) (n : Nat) (t : V) : Method (OpRet V) (Coeff V) := do
  let d ← Method.ask (R := OpRet V) (.const (n+1:ℚ))
  let two ← Method.ask (R := OpRet V) (.const 2)
  let σ ← Method.ask (R := OpRet V) (.const ((n:ℚ)^2/((n:ℚ)^2-1)))
  let rt ← root t
  let cDen ← Method.ask (R := OpRet V) (.mul d rt)
  let pDen ← Method.ask (R := OpRet V) (.mul d t)
  let rank ← Method.ask (R := OpRet V) (.div two pDen)
  pure ⟨cDen,rank,σ⟩

-- Sketch: Three public constants and three ordinary arithmetic
-- operations surround the separately charged square-root subcall.
theorem coeffM_within (root : V → Method (OpRet V) V) (n : Nat) (t : V)
    (hCost B : Nat) (hr : ∀ z, (root z).Within (opFee hCost) B) :
    (coeffM root n t).Within (opFee hCost) (6+B) := by
  unfold coeffM
  refine ((Method.within_ask (R := OpRet V) (.const (n+1:ℚ)) (opFee hCost)).bind (m := 1+(1+(B+(1+(1+1))))) ?_).mono (by simp [opFee]; omega)
  intro d
  refine (Method.within_ask (R := OpRet V) (.const 2) (opFee hCost)).bind ?_
  intro two
  refine (Method.within_ask (R := OpRet V) (.const ((n:ℚ)^2/((n:ℚ)^2-1))) (opFee hCost)).bind ?_
  intro σ
  refine (hr t).bind ?_
  intro rt
  refine (Method.within_ask (R := OpRet V) (.mul d rt) (opFee hCost)).bind ?_
  intro cDen
  refine (Method.within_ask (R := OpRet V) (.mul d t) (opFee hCost)).bind ?_
  intro pDen
  exact (Method.within_ask (R := OpRet V) (.div two pDen) (opFee hCost)).bind (m := 0) fun _ => Method.within_pure _ _

def centerM [Inhabited V] (c u : Vec V n) (d : V) : Method (OpRet V) (Vec V n) :=
  Method.gather (fun i => do
    let dx ← Method.ask (R := OpRet V) (.div (u i) d)
    Method.ask (R := OpRet V) (.sub (c i) dx))

theorem centerM_within [Inhabited V] (c u : Vec V n) (d : V) (hCost : Nat) :
    (centerM c u d).Within (opFee hCost) (n*2) := by
  unfold centerM
  apply gather_within
  intro i
  exact (Method.within_ask (R := OpRet V) (.div (u i) d) (opFee hCost)).bind
    (fun v => Method.within_ask (R := OpRet V) (.sub (c i) v) (opFee hCost))

def shapeM [Inhabited V] (P : Mat V n) (u : Vec V n) (rank σ : V) :
    Method (OpRet V) (Mat V n) :=
  Method.gather (fun i => Method.gather (fun j => do
    let w ← Method.ask (R := OpRet V) (.mul (u i) (u j))
    let v ← Method.ask (R := OpRet V) (.mul rank w)
    let p ← Method.ask (R := OpRet V) (.sub (P i j) v)
    Method.ask (R := OpRet V) (.mul σ p)))

-- Sketch: Each output matrix entry is computed once using four
-- primitive operations and the shared old Pa vector.
theorem shapeM_within [Inhabited V] (P : Mat V n) (u : Vec V n) (rank σ : V) (hCost : Nat) :
    (shapeM P u rank σ).Within (opFee hCost) (n*(n*4)) := by
  unfold shapeM
  apply gather_within
  intro i
  apply gather_within
  intro j
  exact (Method.within_ask (R := OpRet V) (.mul (u i) (u j)) (opFee hCost)).bind (m := 3) fun w =>
    (Method.within_ask (R := OpRet V) (.mul rank w) (opFee hCost)).bind (m := 2) fun v =>
      (Method.within_ask (R := OpRet V) (.sub (P i j) v) (opFee hCost)).bind (m := 1) fun p =>
        Method.within_ask (R := OpRet V) (.mul σ p) (opFee hCost)

def cutM [Inhabited V] (root : V → Method (OpRet V) V) (s : Frame V n) (a : Vec V n) :
    Method (OpRet V) (Frame V n) := do
  let zero ← Method.ask (R := OpRet V) (.const 0)
  let u ← matVecM zero s.2 a
  let t ← dotM zero a u
  let co ← coeffM root n t
  let c ← centerM s.1 u co.centerDen
  let P ← shapeM s.2 u co.rankCoeff co.shapeScale
  pure (c,P)

-- Sketch: Both complete matrix traversals, the final dot product,
-- the center update and all scalar coefficients are charged.
-- The only external numerical fee is the explicit root call.
theorem cutM_within [Inhabited V] (root : V → Method (OpRet V) V) (s : Frame V n) (a : Vec V n)
    (hCost B : Nat) (hr : ∀ z, (root z).Within (opFee hCost) B) :
    (cutM root s a).Within (opFee hCost) (6*n^2+4*n+7+B) := by
  unfold cutM
  refine ((Method.within_ask (R := OpRet V) (.const 0) (opFee hCost)).bind (m := n*(2*n)+(2*n+(6+B+(n*2+n*(n*4))))) ?_).mono ?_
  · intro zero
    refine (matVecM_within (V := V) zero s.2 a hCost).bind ?_
    intro u
    refine (dotM_within (V := V) zero a u hCost).bind ?_
    intro t
    refine (coeffM_within root n t hCost B hr).bind ?_
    intro co
    refine (centerM_within (V := V) s.1 u co.centerDen hCost).bind ?_
    intro c
    exact (shapeM_within (V := V) s.2 u co.rankCoeff co.shapeScale hCost).bind (m := 0) fun _ => Method.within_pure _ _
  · simp only [opFee]
    ring_nf
    omega

end BlockFlow.Rbcd.Ellipsoid.Solver.Dense
