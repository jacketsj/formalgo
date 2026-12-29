import MachineTests.MethodFoldPilot
import MachineTests.ExpectCompilerFailure
import Engine.MethodListFoldCompiler

/-! Express the existing P4b source using the generic bounded traversal forms.
The equations are equalities of open methods for every opaque scalar type.
The build probe checks that service closure removes every residual method. -/
namespace BlockFlowCompilerPilot
open Engine BlockFlow BlockFlow.Spec BlockFlow.Impl
open private BlockFlow.Impl.p4b_sumPhi BlockFlow.Impl.p4b_bisectM
  BlockFlow.Impl.p4b_groupM from BlockFlow.Impl.TrimLam
open private BlockFlowCompilerPilot.phiElement from MachineTests.MethodFoldPilot

variable {V : Type} {n m J L K : Nat}

private def bisectStep (x : IpmIn V n m J L K) (es : List (Fin m)) (th : V)
    (state : V × V) : Method (OpRet V) (V × V) := do
  let s ← l3a_add state.1 state.2
  let two ← l3a_const 2
  let mid ← l3a_div s two
  let pm ← Method.foldMaprM (BlockFlowCompilerPilot.phiElement x mid) l3a_add (l3a_const 0) es
  let b ← l3a_le pm th
  pure (if b then (state.1, mid) else (mid, state.2))

private theorem bisect_source (x : IpmIn V n m J L K) (es : List (Fin m)) (th : V)
    (nb : Nat) (lo hi : V) :
    BlockFlow.Impl.p4b_bisectM x es th nb lo hi =
      (Method.iterateM (bisectStep x es th) nb (lo,hi) >>= fun s => pure s.2) := by
  induction nb generalizing lo hi with
  | zero => rfl
  | succ nb ih =>
    simp only [BlockFlow.Impl.p4b_bisectM, Method.iterateM, bisectStep, fold_source, bind_assoc,
      pure_bind, ih]
    congr 1
    funext s
    congr 1
    funext two
    congr 1
    funext mid
    congr 1
    funext pm
    congr 1
    funext b
    cases b <;> rfl

private theorem members_source (x : IpmIn V n m J L K) (es : List (Fin m)) (z0 : V) :
    l3a_Pmembers x z0 es = es.foldrM (fun e rest => do
      let t ← l3a_mul (x.coeff e) (x.flow e)
      l3a_add t rest) z0 := by
  induction es with
  | nil => simp only [l3a_Pmembers, List.foldrM_nil]
  | cons e rest ih => simp only [l3a_Pmembers, List.foldrM_cons, ih]

private def groupSource [Inhabited V] (x : IpmIn V n m J L K) (j : Fin J) (nb : Nat) :
    Method (OpRet V) V := do
  let zero ← l3a_const 0
  let c3 ← l3a_const 3
  let z := x.load j
  let th ← l3a_mul c3 z
  let Pval ← (x.members j).foldrM (fun e rest => do
    let t ← l3a_mul (x.coeff e) (x.flow e)
    l3a_add t rest) zero
  let test ← l3a_le Pval th
  if test then pure zero else do
    let kq ← l3a_const ((x.groupSize j : ℕ) : ℚ)
    let hi ← l3a_div kq z
    let out ← Method.iterateM (bisectStep x (x.members j) th) nb (zero,hi)
    pure out.2

private theorem group_source [Inhabited V] (x : IpmIn V n m J L K) (j : Fin J) (nb : Nat) :
    BlockFlow.Impl.p4b_groupM x j nb = groupSource x j nb := by
  simp only [BlockFlow.Impl.p4b_groupM, groupSource, members_source, bisect_source]
  congr 1
  funext zero
  congr 1
  funext c3
  congr 1
  funext th
  congr 1
  funext Pval
  congr 1
  funext test
  cases test <;> rfl

private theorem buildFin_source {A : Type} {N : Nat}
    (f : Fin N → Method (OpRet V) A) (init : Fin N → A) (xs : List (Fin N)) :
    l3a_buildFinArray f init xs = xs.foldlM (fun arr j => do
      let v ← f j
      pure (Function.update arr j v)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons j rest ih => simp only [l3a_buildFinArray, List.foldlM_cons, bind_assoc, pure_bind, ih]

private theorem trim_source [Inhabited V] (x : IpmIn V n m J L K) (nb : Nat) :
    trimLamM x nb = (List.finRange J).foldlM (fun arr j => do
      let v ← groupSource x j nb
      pure (Function.update arr j v)) (fun _ => default) := by
  rw [trimLamM, buildFin_source]
  simp only [group_source]

theorem trimNormalized : Method.Solves
    (fun p : IpmIn ℝ n m J L K × ℕ =>
      ((List.finRange J).foldlM (fun arr j => do
        let v ← groupSource p.1 j p.2
        pure (Function.update arr j v)) (fun _ => default)).link exact)
    (fun p lam => lam = evalExact (trimLamM p.1 p.2)) := by
  intro p
  simpa only [trim_source] using (pilotTrimEval p)


/-- The original trimming method, with all provider requests normalized to
ordinary scalar operations and all three traversals retained as loops. -/
theorem trimClosed : Method.FunctionSolves
    (fun x : IpmIn ℝ 1 2 1 0 1 × Nat =>
      (List.finRange 1).foldl (fun arr j => Function.update arr j
        (if decide ((x.1.members j).foldr (fun e s => x.1.coeff e * x.1.flow e + s)
            ((0 : ℚ) : ℝ) ≤ ((3 : ℚ) : ℝ) * x.1.load j) = true then
          ((0 : ℚ) : ℝ)
        else
          (Nat.iterate (fun t : ℝ × ℝ =>
            if decide ((x.1.members j).foldr (fun e s => x.1.coeff e * x.1.flow e /
                (((1 : ℚ) : ℝ) + (t.1 + t.2) / ((2 : ℚ) : ℝ) *
                  (x.1.coeff e * x.1.flow e)) + s) ((0 : ℚ) : ℝ) ≤
                ((3 : ℚ) : ℝ) * x.1.load j) = true then
              (t.1, (t.1 + t.2) / ((2 : ℚ) : ℝ))
            else ((t.1 + t.2) / ((2 : ℚ) : ℝ), t.2)) x.2
            (((0 : ℚ) : ℝ), ((x.1.groupSize j : ℚ) : ℝ) / x.1.load j)).2))
        (fun _ => default))
    (fun p lam => lam = evalExact (trimLamM p.1 p.2)) :=
  lower_method% (Method.Solves.function
    (trimNormalized (n := 1) (m := 2) (J := 1) (L := 0) (K := 1)) pilotProvider)

-- The nested continuation still refers to source index values in the
-- members traversal, although the first real scalar fold now presents.
#expect_compile_failure ["MachineKit.Control.Quote.bindValue", "Coordinates.read",
  "still refers to an index of the source type"] from trimClosed

end BlockFlowCompilerPilot
