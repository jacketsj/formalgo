import BlockFlow.Rbcd.BlockSolver.Arithmetic.Domain

/-! # Actual block residual callback

Evaluate the block-local F oracle once on the selected coordinates.
The other operations use the precomputed block rate and right-hand
side. Both padding axes use only H; each selected coordinate uses
H and three ordinary scalar requests. No global matrix or residual
scan occurs in a probe. -/
namespace BlockFlow.Rbcd.BlockSolver.Arithmetic
open Engine BlockFlow.Spec Ellipsoid.Solver.Dense

variable {S : SaddleSystem} {i : Fin S.q} {V : Type}

/-- A local F oracle supplying one entire block in one invocation. -/
abbrev BlockCall (S : SaddleSystem) (i : Fin S.q) (V : Type) :=
  (Fiber S i→V) → Method (OpRet V) (Fiber S i→V)

def gradientCellM (axis : Layout S i) (rate : V) (rhs : Fiber S i→V)
    (x : Vec V (dim S i)) (f : Fiber S i→V) (j : Fin (dim S i)) : Method (OpRet V) V := do
  let hx : V ← Method.ask (R:=OpRet V) (.H (x j))
  match axis.symm j with
  | .inl _ => pure hx
  | .inr c =>
    let sc : V ← Method.ask (R:=OpRet V) (.div (f c) rate)
    let rc : V ← Method.ask (R:=OpRet V) (.sub sc (rhs c))
    Method.ask (R:=OpRet V) (.add hx rc)

def gradientM [Inhabited V] (axis : Layout S i) (FCall : BlockCall S i V)
    (rate : V) (rhs : Fiber S i→V) : GradCall V (dim S i) := fun x=>do
  let f ← FCall (fun c=>x (axis (.inr c)))
  Method.gather (gradientCellM axis rate rhs x f)

-- Sketch: H is an existing priced scalar operation; a selected
-- coordinate pays exactly three extra ordinary scalar operations.
theorem gradientCellM_within (axis : Layout S i) (rate : V) (rhs : Fiber S i→V)
    (x : Vec V (dim S i)) (f : Fiber S i→V) (j : Fin (dim S i)) (hCost : Nat) :
    (gradientCellM axis rate rhs x f j).Within (opFee hCost) (hCost+3) := by
  unfold gradientCellM
  refine (Method.within_ask (R:=OpRet V) (.H (x j)) (opFee hCost)).bind (m:=3) ?_
  intro hx
  split
  · exact Method.within_pure _ _
  · rename_i c he
    exact (Method.within_ask (R:=OpRet V) (.div (f c) rate) (opFee hCost)).bind (m:=2) fun sc=>
      (Method.within_ask (R:=OpRet V) (.sub sc (rhs c)) (opFee hCost)).bind (m:=1) fun rc=>
        Method.within_ask (R:=OpRet V) (.add hx rc) (opFee hCost)

-- Sketch: Charge the single block oracle call and every entry
-- of the explicit output gather. This bound holds on all replies.
theorem gradientM_within [Inhabited V] (axis : Layout S i) (FCall : BlockCall S i V)
    (rate : V) (rhs : Fiber S i→V) (x : Vec V (dim S i)) (hCost Ffee : Nat)
    (hF : ∀ a,(FCall a).Within (opFee hCost) Ffee) :
    (gradientM axis FCall rate rhs x).Within (opFee hCost) (Ffee+dim S i*(hCost+3)) := by
  unfold gradientM
  refine (hF _).bind ?_
  intro f
  exact gather_within (gradientCellM_within axis rate rhs x f · hCost)

end BlockFlow.Rbcd.BlockSolver.Arithmetic
