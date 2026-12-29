import BlockFlow.Spec.LocalStep

/-!
# L2d: bisection block response for one-coordinate blocks (task L2d, PLAN §3B, D12)

`phiM` evaluates the scalar block equation `φ(t) = H t + F_c(t)/R − ρ` with 5 service calls.
`bisectM` performs `n` halvings exactly like `Gen.Bisection.bisect` (midpoint `(lo+hi)/2`,
keep the right half when `φ(mid) ≤ 0`). Both are generic over the opaque scalar type `V`.

With `ρ` and `R` the block's right-hand side and rate, the result at `ℝ` is
`bisect a b (φ ≤ 0) n`, which `Rbcd.SaddleSystem.solve1D` (R4) shows is an `ω`-inexact response.

Frozen (manager-written, PLAN D11/D12).
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd

variable {V : Type} {N : ℕ}

/-- `φ(t) = H t + F_c(t) / R − ρ`. -/
def phiM (c : Fin N) (ρ R t : V) : Method (LRet V N) V := do
  let h ← Method.ask (R := LRet V N) (.inl (.H t))
  let f ← Method.ask (R := LRet V N) (.inr (c, t))
  let q ← Method.ask (R := LRet V N) (.inl (.div f R))
  let s ← Method.ask (R := LRet V N) (.inl (.add h q))
  Method.ask (R := LRet V N) (.inl (.sub s ρ))

/-- `n` bisection halvings on `[lo, hi]`; returns the final lower endpoint. -/
def bisectM (c : Fin N) (ρ R : V) : ℕ → V → V → Method (LRet V N) V
  | 0, lo, _ => pure lo
  | n + 1, lo, hi => do
      let s ← Method.ask (R := LRet V N) (.inl (.add lo hi))
      let two ← Method.ask (R := LRet V N) (.inl (.const 2))
      let m ← Method.ask (R := LRet V N) (.inl (.div s two))
      let p ← phiM c ρ R m
      let z ← Method.ask (R := LRet V N) (.inl (.const 0))
      let t : Bool ← Method.ask (R := LRet V N) (.inl (.le p z))
      if t then bisectM c ρ R n m hi else bisectM c ρ R n lo m

def opRval : (q : OpQ ℝ) → OpR q → OpRet ℝ q
  | .const _, z => z.val
  | .add _ _, z => z.val
  | .sub _ _, z => z.val
  | .mul _ _, z => z.val
  | .div _ _, z => z.val
  | .abs _, z => z.val
  | .le _ _, z => z.val
  | .H _, z => z.val
  | .Hinv _, z => z.val

lemma exact_ensures (q : OpQ ℝ) (P : OpRet ℝ q → Prop) :
    (exact q).Ensures P ↔ ∀ z : OpR q, P (opRval q z) := by
  cases q <;> simp [exact, opRval, OpRet, Method.ensures_ask]

lemma exactL_inl_of (S : SaddleSystem) (q : OpQ ℝ) (P : OpRet ℝ q → Prop)
    (h : ∀ z : OpR q, P (opRval q z)) :
    ((exactL S) (.inl q)).Ensures P := by
  unfold exactL
  dsimp only
  exact Method.Ensures.link ((exact_ensures q P).mpr h) _

lemma exactL_inr_ensures (S : SaddleSystem) (c : Fin S.N) (t : ℝ) (P : ℝ → Prop) :
    ((exactL S) (.inr (c, t))).Ensures P ↔
      ∀ z : ℝ, z = S.F (fun _ => t) c → P z := by
  unfold exactL
  simp only [Method.ensures_bind, Method.ensures_ask, Method.ensures_pure]
  constructor
  · intro h z hz
    exact h ⟨z, hz⟩
  · intro h z
    exact h z.val z.property

lemma exactL_inl_ask_of (S : SaddleSystem) (q : OpQ ℝ) (P : OpRet ℝ q → Prop)
    (h : ∀ z : OpR q, P (opRval q z)) :
    ((Method.link (exactL S)
      (Method.ask (R := LRet ℝ S.N) (.inl q)))).Ensures P := by
  rw [Method.link_ask]
  exact exactL_inl_of S q P h

-- Sketch: unfold phiM; `Method.ensures_bind`/`ensures_ask` through `Method.link` (the link of
-- an ask is the reduction's method: `exactL` asks once and returns `.val`); the reply facts give
-- the value. Then `SaddleSystem.phi1` unfolds to the same expression once
-- `S.F (Function.update r c t) c = S.F (fun _ => t) c` (from `S.F_local` and `hsingle`).
/-- `phiM` computes the scalar block equation. -/
theorem phiM_spec (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (c : Fin S.N)
    (hsingle : ∀ c', S.blk c' = S.blk c → c' = c) {ρ R : ℝ}
    (hR : R = S.blockRate r v (S.blk c))
    (hρ : ρ = H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) / R) (t : ℝ) :
    ((phiM c ρ R t).link (exactL S)).Ensures (fun y => y = S.phi1 r v c t) := by
  unfold phiM
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine exactL_inl_of S (.H t) _ ?_
  intro h
  dsimp only [opRval]
  refine (exactL_inr_ensures S c t _).mpr ?_
  intro f hf
  subst f
  refine exactL_inl_of S (.div (S.F (fun _ => t) c) R) _ ?_
  intro q
  dsimp only [opRval] at q ⊢
  rw [show q.val = S.F (fun _ => t) c / R from q.property]
  refine exactL_inl_of S (.add h.val (S.F (fun _ => t) c / R)) _ ?_
  intro s
  dsimp only [opRval] at s ⊢
  rw [show s.val = h.val + S.F (fun _ => t) c / R from s.property]
  refine exactL_inl_ask_of S (.sub (h.val + S.F (fun _ => t) c / R) ρ) _ ?_
  intro z
  dsimp only [opRval] at z ⊢
  rw [show z.val = (h.val + S.F (fun _ => t) c / R) - ρ from z.property]
  have hF : S.F (fun _ => t) c = S.F (Function.update r c t) c := by
    apply S.F_local (fun _ => t) (Function.update r c t) c
    intro c' hc'
    have hc := hsingle c' hc'
    rw [hc]
    simp
  rw [hR] at hρ ⊢
  rw [show h.val = H t from h.property, hρ]
  simp only [SaddleSystem.phi1, hF]

lemma phiM_within (hCost fCost : ℕ) (c : Fin N) (ρ R t : V) :
    (phiM c ρ R t).Within (lFee hCost fCost) (hCost + fCost + 3) := by
  unfold phiM
  change (Method.ask (R := LRet V N) (.inl (.H t)) >>= fun h =>
    Method.ask (R := LRet V N) (.inr (c, t)) >>= fun f =>
    Method.ask (R := LRet V N) (.inl (.div f R)) >>= fun q =>
    Method.ask (R := LRet V N) (.inl (.add h q)) >>= fun s =>
    Method.ask (R := LRet V N) (.inl (.sub s ρ))).Within (lFee hCost fCost)
      (hCost + (fCost + (1 + (1 + 1))))
  refine (Method.within_ask (R := LRet V N) (.inl (.H t)) (lFee hCost fCost)).bind ?_
  intro h
  refine (Method.within_ask (R := LRet V N) (.inr (c, t)) (lFee hCost fCost)).bind ?_
  intro f
  refine (Method.within_ask (R := LRet V N) (.inl (.div f R)) (lFee hCost fCost)).bind ?_
  intro q
  refine (Method.within_ask (R := LRet V N) (.inl (.add h q)) (lFee hCost fCost)).bind ?_
  intro s
  have hlast := Method.within_ask (R := LRet V N) (.inl (.sub s ρ)) (lFee hCost fCost)
  simpa [lFee, opFee, LRet, OpRet] using hlast

-- Sketch: induction on n generalizing lo hi; `Gen.Bisection.bisect`/`bisectInterval` with
-- `Function.iterate_succ_apply` (first step, then the rest) and `bisectStep`/`mid`; the
-- comparison reply is `decide (φ m ≤ 0)` by `phiM_spec`.
/-- **Correctness at `ℝ`.** -/
theorem bisectM_spec (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (c : Fin S.N)
    (hsingle : ∀ c', S.blk c' = S.blk c → c' = c) {ρ R : ℝ}
    (hR : R = S.blockRate r v (S.blk c))
    (hρ : ρ = H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) / R)
    [DecidablePred fun x => S.phi1 r v c x ≤ 0] (n : ℕ) (a b : ℝ) :
    ((bisectM c ρ R n a b).link (exactL S)).Ensures
      (fun y => y = Gen.Bisection.bisect a b (fun x => S.phi1 r v c x ≤ 0) n) := by
  induction n generalizing a b with
  | zero =>
      unfold bisectM
      rfl
  | succ n ih =>
      unfold bisectM
      simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
      refine exactL_inl_of S (.add a b) _ ?_
      intro zs
      dsimp only [opRval]
      rw [show zs.val = a + b from zs.property]
      refine exactL_inl_of S (.const 2) _ ?_
      intro ztwo
      dsimp only [opRval]
      have htwo : ztwo.val = (2 : ℝ) := by simpa using ztwo.property
      rw [htwo]
      refine exactL_inl_of S (.div (a + b) 2) _ ?_
      intro zm
      dsimp only [opRval]
      have hm : zm.val = Gen.Bisection.mid a b := by
        rw [Gen.Bisection.mid]
        exact zm.property
      rw [hm]
      refine (phiM_spec S r v c hsingle hR hρ (Gen.Bisection.mid a b)).weaken ?_
      intro p hp
      subst p
      refine exactL_inl_of S (.const 0) _ ?_
      intro z0
      dsimp only [opRval]
      have h0 : z0.val = (0 : ℝ) := by simpa using z0.property
      rw [h0]
      refine exactL_inl_of S (.le (S.phi1 r v c (Gen.Bisection.mid a b)) 0) _ ?_
      intro zt
      dsimp only [opRval]
      have hstep_true (hP : S.phi1 r v c (Gen.Bisection.mid a b) ≤ 0) :
          Gen.Bisection.bisect a b (fun x => S.phi1 r v c x ≤ 0) (n + 1) =
            Gen.Bisection.bisect (Gen.Bisection.mid a b) b
              (fun x => S.phi1 r v c x ≤ 0) n := by
        unfold Gen.Bisection.bisect Gen.Bisection.bisectInterval Gen.Bisection.bisectStep
        rw [Function.iterate_succ_apply]
        simp [hP]
      have hstep_false (hP : ¬ S.phi1 r v c (Gen.Bisection.mid a b) ≤ 0) :
          Gen.Bisection.bisect a b (fun x => S.phi1 r v c x ≤ 0) (n + 1) =
            Gen.Bisection.bisect a (Gen.Bisection.mid a b)
              (fun x => S.phi1 r v c x ≤ 0) n := by
        unfold Gen.Bisection.bisect Gen.Bisection.bisectInterval Gen.Bisection.bisectStep
        rw [Function.iterate_succ_apply]
        simp [hP]
      cases hb : zt.val with
      | false =>
          have hP : ¬ S.phi1 r v c (Gen.Bisection.mid a b) ≤ 0 :=
            @of_decide_eq_false (S.phi1 r v c (Gen.Bisection.mid a b) ≤ 0)
              ((S.phi1 r v c (Gen.Bisection.mid a b)).decidableLE 0)
              (zt.property.symm.trans hb)
          simp only [Bool.false_eq_true, if_false]
          rw [hstep_false hP]
          exact ih a (Gen.Bisection.mid a b)
      | true =>
          have hP : S.phi1 r v c (Gen.Bisection.mid a b) ≤ 0 :=
            @of_decide_eq_true (S.phi1 r v c (Gen.Bisection.mid a b) ≤ 0)
              ((S.phi1 r v c (Gen.Bisection.mid a b)).decidableLE 0)
              (zt.property.symm.trans hb)
          simp only [if_true]
          rw [hstep_true hP]
          exact ih (Gen.Bisection.mid a b) b

-- Sketch: per halving 3 + (5 calls of phiM: hCost + fCost + 3) + 2 = hCost + fCost + 8;
-- induction on n with `Within.bind`, `Method.within_ask`, `within_pure` (Engine/Allowance.lean).
/-- **Cost**: `n · (hCost + fCost + 8)` scalar/oracle charges. -/
theorem bisectM_within (hCost fCost : ℕ) (c : Fin N) (ρ R : V) (n : ℕ) (a b : V) :
    (bisectM c ρ R n a b).Within (lFee hCost fCost) (n * (hCost + fCost + 8)) := by
  induction n generalizing a b with
  | zero =>
      unfold bisectM
      exact Method.within_pure a _
  | succ n ih =>
      have htarget : (n + 1) * (hCost + fCost + 8) =
          1 + (1 + (1 + ((hCost + fCost + 3) +
            (1 + (1 + n * (hCost + fCost + 8)))))) := by ring
      rw [htarget]
      unfold bisectM
      change (Method.ask (R := LRet V N) (.inl (.add a b)) >>= fun s =>
        Method.ask (R := LRet V N) (.inl (.const 2)) >>= fun two =>
        Method.ask (R := LRet V N) (.inl (.div s two)) >>= fun m =>
        phiM c ρ R m >>= fun p =>
        Method.ask (R := LRet V N) (.inl (.const 0)) >>= fun z =>
        Method.ask (R := LRet V N) (.inl (.le p z)) >>= fun (t : Bool) =>
        if t then bisectM c ρ R n m b else bisectM c ρ R n a m).Within
        (lFee hCost fCost)
        (1 + (1 + (1 + ((hCost + fCost + 3) +
          (1 + (1 + n * (hCost + fCost + 8)))))))
      refine (Method.within_ask (R := LRet V N) (.inl (.add a b)) (lFee hCost fCost)).bind ?_
      intro s
      refine (Method.within_ask (R := LRet V N) (.inl (.const 2)) (lFee hCost fCost)).bind ?_
      intro two
      refine (Method.within_ask (R := LRet V N) (.inl (.div s two)) (lFee hCost fCost)).bind ?_
      intro m
      refine (phiM_within hCost fCost c ρ R m).bind ?_
      intro p
      refine (Method.within_ask (R := LRet V N) (.inl (.const 0)) (lFee hCost fCost)).bind ?_
      intro z
      refine (Method.within_ask (R := LRet V N) (.inl (.le p z)) (lFee hCost fCost)).bind ?_
      intro t
      cases t
      · simp only [Bool.false_eq_true, if_false]
        simpa using ih a m
      · simp only [if_true]
        simpa using ih m b

end BlockFlow.Impl
