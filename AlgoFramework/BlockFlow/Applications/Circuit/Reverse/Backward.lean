import BlockFlow.Applications.Circuit.Reverse.Derivative

/-! # Reverse traversal of the shared value table

The last adjoint is consumed once. Its contributions update the
prefix of the adjoint table, while the saved prefix of forward
values supplies the gate coefficients. The traversal then
continues on the preceding DAG.
-/
namespace BlockFlow.Applications.Circuit.Reverse

open Engine BlockFlow.Spec Gen.Curvature

variable {J n : ℕ} {V : Type}

def backwardM : {n : ℕ} → DAG J n → Vector V n → Vector V n → Vector V J →
    Method (OpRet V) (Vector V J)
  | _, .empty, _, _, b => pure b
  | _, .snoc (n := n) earlier g, v, a, b => do
    let v' := v.pop
    let r ← backwardGateM g v' a.pop b a[n]
    backwardM earlier v' r.1 r.2

theorem backwardM_work (d : DAG J n) (v a : Vector V n) (b : Vector V J) (hCost : ℕ) :
    (backwardM d v a b).Within (opFee hCost) (5*n) := by
  induction d generalizing b with
  | empty => exact Method.within_pure _ _
  | @snoc n earlier gate ih =>
    have hw : 5 + 5*n ≤ 5*(n+1) := by omega
    exact ((backwardGateM_work gate v.pop a.pop b a[n] hCost).bind fun r =>
      ih v.pop r.1 r.2).mono hw

-- Sketch: At a backward step the pairing with all remaining
-- vertex tangents plus the pairing with the input adjoints is
-- unchanged. The processed vertex's pairing is supplied by the
-- gate tangent identity. At the empty DAG only input adjoints remain.
theorem backwardM_pair (d : DAG J n) (hs : d.Defined (fun _ => 0))
    {x : Fin J → ℝ} (hx : x ∈ posOrthant) (h : Fin J → ℝ)
    (a : Vector ℝ n) (b : Vector ℝ J) :
    dot (evalExact (backwardM d (d.values x) a b)) h =
      dot a (fun i => deriv (d.vertexLine x h i) 0) + dot b h := by
  induction d generalizing b with
  | empty => simp [backwardM,dot]
  | @snoc n earlier g ih =>
    have hs' : earlier.Defined (fun _ => 0) := hs.1
    have hv : ((earlier.snoc g).values x).pop = earlier.values x := by
      simp [DAG.values]
    simp only [backwardM,evalExact_bind,hv]
    let r := evalExact (backwardGateM g (earlier.values x) a.pop b a[n])
    let dt (i : Fin n) := deriv (earlier.vertexLine x h i) 0
    change dot (evalExact (backwardM earlier (earlier.values x) r.1 r.2)) h = _
    rw [ih hs' r.1 r.2]
    change dot r.1 dt + dot r.2 h = _
    rw [show dot r.1 dt + dot r.2 h = dot a.pop dt + dot b h +
        a[n] * tangent g (earlier.values x) h dt from
      backwardGateM_pair g (earlier.values x) a.pop b a[n] dt h]
    rw [dot_pop,vertex_tangent earlier g hs hx h]
    have he : (fun i : Fin n => deriv ((earlier.snoc g).vertexLine x h i.castSucc) 0) = dt := by
      funext i
      rw [DAG.vertexLine_prior]
    have hdot := congrArg (fun f : Fin n → ℝ => dot (n := n) a.pop f) he
    calc
      _ = (dot (n := n) a.pop dt + a[n] * tangent g (earlier.values x) h dt) + dot b h :=
        add_right_comm _ _ _
      _ = _ := congrArg
        (fun z => z + a[n] * tangent g (earlier.values x) h dt + dot b h) hdot.symm

end BlockFlow.Applications.Circuit.Reverse
