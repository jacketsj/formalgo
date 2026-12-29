import BlockFlow.Impl.Point.View
import BlockFlow.Impl.NewPoint
import Engine.MethodGather

/-!
# Vector-based point update over indexed events

D12 and D20. Each scalar operation uses the original service. The
equality below includes the sequence of requests for *every* choice
of replies, even ones without the usual arithmetic interpretation.
-/

namespace BlockFlow.Impl.Point

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

private def total (xs : List V) : Method (OpRet V) V := do
  let z ← l3a_const (V := V) 0
  xs.foldlM l3a_add z

private def factor (t : V) : Method (OpRet V) V := do
  let ht ← l3a_mul x.h t
  let one ← l3a_const (V := V) 1
  let s ← l3a_add one ht
  let zero ← l3a_const (V := V) 0
  let nonpos ← l3a_le s zero
  if nonpos then pure one else pure s

private def move (t y : V) : Method (OpRet V) V := do
  let fac ← factor x t
  l3a_mul y fac

private def weight (e : Fin (m + m)) : V :=
  if h : e.val < m then x.flow ⟨e.val, h⟩ else x.slack ⟨e.val - m, by omega⟩

variable [Inhabited V]

private def coefficient (a : View V n m L) (v : Fin (L + J) → V) (k : Fin L) :
    Method (OpRet V) V :=
  match _h : x.cuts k with
  | [] => pure default
  | _ :: _ => do
    let w ← total ((a.boundary k).map (weight x))
    l3a_div (v (l3a_pCut k)) w

/-- Arithmetic over a supplied schedule. The result of each sequential
loop is read through a vector. -/
def run (a : View V n m L)
    (r : Fin (m + (m + J)) → V) (v : Fin (L + J) → V) :
    Method (OpRet V) (IpmPoint V n m J) := do
  let f' ← Method.gather (fun e => move x (r (l3a_cFlow e)) (x.flow e))
  let s' ← Method.gather (fun e => move x (r (l3a_cSlack e)) (x.slack e))
  let z' ← Method.gather (fun j => move x (r (l3a_cLoad j)) (x.load j))
  let q ← Method.gather (coefficient x a v)
  let ah ← l3a_mul x.alpha x.h
  let yBal' ← Method.gather (fun w => do
    let s ← total (a.balance q w)
    let t ← l3a_mul ah s
    l3a_add (x.yBal w) t)
  let yCap' ← Method.gather (fun e => do
    let sp ← total (a.plus q e)
    let sn ← total (a.minus q e)
    let diff ← l3a_sub sp sn
    let t ← l3a_mul ah diff
    l3a_add (x.yCap e) t)
  let four ← l3a_const (V := V) 4
  let yLoad' ← Method.gather (fun j => do
    let den ← l3a_mul four (x.load j)
    let ql ← l3a_div (v (l3a_pLoad j)) den
    let t ← l3a_mul ah ql
    l3a_add (x.yLoad j) t)
  pure (f', s', z', yBal', yCap', yLoad')

/-- Prepare the sparse schedule once and share it between all loops. -/
def update (r : Fin (m + (m + J)) → V) (v : Fin (L + J) → V) :
    Method (OpRet V) (IpmPoint V n m J) :=
  run x (indexed (prepare x)) r v

-- Sketch: With the reference view every arithmetic instruction and
-- every index agrees definitionally after replacing vector gathers.
theorem run_dense (r : Fin (m + (m + J)) → V) (v : Fin (L + J) → V) :
    run x (dense x) r v = newPointM x r v := by
  simp only [run, Method.gather_eq]
  rfl

-- Sketch: Rewrite the four schedules extensionally, then use the
-- computation with the reference view.
theorem update_eq (r : Fin (m + (m + J)) → V) (v : Fin (L + J) → V) :
    update x r v = newPointM x r v := by
  rw [update, indexed_prepare, run_dense]

end BlockFlow.Impl.Point

namespace BlockFlow.Impl.Point

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- Expose the constant-size primal coordinate update for measured
consumers of the represented schedule. -/
-- Sketch: Expand the private arithmetic callback.
theorem move_characterization (t y : V) :
    move x t y = (do
      let fac ← do
        let ht ← l3a_mul x.h t
        let one ← l3a_const (V := V) 1
        let s ← l3a_add one ht
        let zero ← l3a_const (V := V) 0
        let nonpos ← l3a_le s zero
        if nonpos then pure one else pure s
      l3a_mul y fac) := by
  unfold move factor
  simp only [bind_assoc]
  congr 1
  funext ht
  congr 1
  funext one
  congr 1
  funext s
  congr 1
  funext zero
  congr 1
  funext nonpos
  cases nonpos <;> rfl

/-- Expose the scalar sum's exact list order. -/
-- Sketch: Expand the private accumulation callback.
theorem total_characterization (xs : List V) :
    total xs = (do let z ← l3a_const 0; xs.foldlM l3a_add z) := rfl

/-- Expose the coordinate read at a split half-edge. -/
-- Sketch: Both values use the corresponding half-edge index.
theorem weight_characterization (e : Fin (m + m)) :
    weight x e = if h : e.val < m then x.flow ⟨e.val,h⟩ else x.slack ⟨e.val-m, by omega⟩ := rfl

/-- Expose the cut callback's empty-row branch and original
boundary sum, keeping its decision on the supplied list. -/
-- Sketch: Split the supplied cut list; both branches coincide.
theorem coefficient_characterization [Inhabited V] (a : View V n m L)
    (v : Fin (L + J) → V) (k : Fin L) :
    coefficient x a v k =
      (match x.cuts k with
      | [] => pure default
      | _ :: _ => do
        let w ← total ((a.boundary k).map (weight x))
        l3a_div (v (l3a_pCut k)) w) := by
  unfold coefficient
  split <;> simp_all

end BlockFlow.Impl.Point
