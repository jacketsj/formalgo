import BlockFlow.Impl.LocalBisect

/-!
# L2e: block response for one-coordinate blocks: bracket search + bisection (task L2e)

Paper §5.2: "In dimension one use bisection"; the bracket is located by searching powers of two.
For the scalar block function `φ` (increasing on the domain `t > lo`):
* `searchUp φ t k`   : double `t` (start `1`) until `φ t > 0`, at most `k` doublings;
* `searchDown φ lo t k`: move `t` (start `0`) halfway towards `lo` until `φ t ≤ 0`, at most
  `k` times;
* `respVal`          : `bisect a b (φ ≤ 0) nBis` on the bracket found.
`respM` computes the same with the opaque-scalar services (D12). Whether the caps suffice
(so that the bracket is valid and the response `ω`-inexact) is a separate analysis lemma.

Frozen (manager-written, PLAN D11/D12).
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec BlockFlow.Rbcd

/-! ## Mathematical definitions -/

/-- Doubling search for a point with `φ t > 0`. -/
noncomputable def searchUp (φ : ℝ → ℝ) : ℝ → ℕ → ℝ
  | t, 0 => t
  | t, k + 1 => if φ t ≤ 0 then searchUp φ (2 * t) k else t

/-- Halving search towards `lo` for a point with `φ t ≤ 0`. -/
noncomputable def searchDown (φ : ℝ → ℝ) (lo : ℝ) : ℝ → ℕ → ℝ
  | t, 0 => t
  | t, k + 1 => if φ t ≤ 0 then t else searchDown φ lo ((t + lo) / 2) k

/-- The response value: bisection on the searched bracket. -/
noncomputable def respVal (φ : ℝ → ℝ) (lo : ℝ) (nUp nDown nBis : ℕ) : ℝ :=
  haveI := Classical.decPred (fun x => φ x ≤ 0)
  Gen.Bisection.bisect (searchDown φ lo 0 nDown) (searchUp φ 1 nUp) (fun x => φ x ≤ 0) nBis

/-! ## Implementation over the services -/

variable {V : Type} {N : ℕ}

/-- `searchUp` with services. -/
def searchUpM (c : Fin N) (ρ R : V) : ℕ → V → Method (LRet V N) V
  | 0, t => pure t
  | k + 1, t => do
      let p ← phiM c ρ R t
      let z ← Method.ask (R := LRet V N) (.inl (.const 0))
      let neg : Bool ← Method.ask (R := LRet V N) (.inl (.le p z))
      if neg then do
        let two ← Method.ask (R := LRet V N) (.inl (.const 2))
        let t2 ← Method.ask (R := LRet V N) (.inl (.mul two t))
        searchUpM c ρ R k t2
      else pure t

/-- `searchDown` with services. -/
def searchDownM (c : Fin N) (ρ R lo : V) : ℕ → V → Method (LRet V N) V
  | 0, t => pure t
  | k + 1, t => do
      let p ← phiM c ρ R t
      let z ← Method.ask (R := LRet V N) (.inl (.const 0))
      let neg : Bool ← Method.ask (R := LRet V N) (.inl (.le p z))
      if neg then pure t
      else do
        let s ← Method.ask (R := LRet V N) (.inl (.add t lo))
        let two ← Method.ask (R := LRet V N) (.inl (.const 2))
        let t' ← Method.ask (R := LRet V N) (.inl (.div s two))
        searchDownM c ρ R lo k t'

/-- The block response. -/
def respM (c : Fin N) (ρ R lo : V) (nUp nDown nBis : ℕ) : Method (LRet V N) V := do
  let zero ← Method.ask (R := LRet V N) (.inl (.const 0))
  let one ← Method.ask (R := LRet V N) (.inl (.const 1))
  let a ← searchDownM c ρ R lo nDown zero
  let b ← searchUpM c ρ R nUp one
  bisectM c ρ R nBis a b

/-! ## Specifications -/

-- Sketch: induction on k generalizing t; `phiM_spec` (Impl/LocalBisect.lean) gives the value of
-- each evaluation; the comparison reply is `decide (φ t ≤ 0)`; the doubling reply is `2 * t`.
-- Through `Method.link`: `Method.link_bind`, `Method.ensures_bind` (see the proofs in
-- Impl/LocalBisect.lean for the exact pattern).
/-- `searchUpM` computes `searchUp` at `ℝ`. -/
theorem searchUpM_spec (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (c : Fin S.N)
    (hsingle : ∀ c', S.blk c' = S.blk c → c' = c) {ρ R : ℝ}
    (hR : R = S.blockRate r v (S.blk c))
    (hρ : ρ = H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) / R) (k : ℕ) (t : ℝ) :
    ((searchUpM c ρ R k t).link (exactL S)).Ensures
      (fun y => y = searchUp (S.phi1 r v c) t k) := by
  induction k generalizing t with
  | zero =>
      unfold searchUpM searchUp
      rfl
  | succ k ih =>
      unfold searchUpM searchUp
      simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
      refine (phiM_spec S r v c hsingle hR hρ t).weaken ?_
      intro p hp
      subst p
      refine exactL_inl_of S (.const 0) _ ?_
      intro z
      dsimp only [opRval]
      have h0 : z.val = (0 : ℝ) := by simpa using z.property
      rw [h0]
      refine exactL_inl_of S (.le (S.phi1 r v c t) 0) _ ?_
      intro neg
      dsimp only [opRval]
      cases hb : neg.val with
      | false =>
          have hP : ¬ S.phi1 r v c t ≤ 0 :=
            @of_decide_eq_false (S.phi1 r v c t ≤ 0)
              ((S.phi1 r v c t).decidableLE 0)
              (neg.property.symm.trans hb)
          simp only [Bool.false_eq_true, if_false, if_neg hP]
          rfl
      | true =>
          have hP : S.phi1 r v c t ≤ 0 :=
            @of_decide_eq_true (S.phi1 r v c t ≤ 0)
              ((S.phi1 r v c t).decidableLE 0)
              (neg.property.symm.trans hb)
          simp only [if_true, if_pos hP, Method.link_bind, Method.link_ask,
            Method.ensures_bind]
          refine exactL_inl_of S (.const 2) _ ?_
          intro ztwo
          dsimp only [opRval]
          have htwo : ztwo.val = (2 : ℝ) := by simpa using ztwo.property
          rw [htwo]
          refine exactL_inl_of S (.mul 2 t) _ ?_
          intro zt2
          dsimp only [opRval]
          have h2t : zt2.val = 2 * t := by simpa using zt2.property
          rw [h2t]
          exact ih (2 * t)

/-- `searchDownM` computes `searchDown` at `ℝ`. -/
theorem searchDownM_spec (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (c : Fin S.N)
    (hsingle : ∀ c', S.blk c' = S.blk c → c' = c) {ρ R : ℝ}
    (hR : R = S.blockRate r v (S.blk c))
    (hρ : ρ = H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) / R) (lo : ℝ) (k : ℕ)
    (t : ℝ) :
    ((searchDownM c ρ R lo k t).link (exactL S)).Ensures
      (fun y => y = searchDown (S.phi1 r v c) lo t k) := by
  induction k generalizing t with
  | zero =>
      unfold searchDownM searchDown
      rfl
  | succ k ih =>
      unfold searchDownM searchDown
      simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
      refine (phiM_spec S r v c hsingle hR hρ t).weaken ?_
      intro p hp
      subst p
      refine exactL_inl_of S (.const 0) _ ?_
      intro z
      dsimp only [opRval]
      have h0 : z.val = (0 : ℝ) := by simpa using z.property
      rw [h0]
      refine exactL_inl_of S (.le (S.phi1 r v c t) 0) _ ?_
      intro neg
      dsimp only [opRval]
      cases hb : neg.val with
      | true =>
          have hP : S.phi1 r v c t ≤ 0 :=
            @of_decide_eq_true (S.phi1 r v c t ≤ 0)
              ((S.phi1 r v c t).decidableLE 0)
              (neg.property.symm.trans hb)
          simp only [if_true]
          simp only [if_pos hP]
          rfl
      | false =>
          have hP : ¬ S.phi1 r v c t ≤ 0 :=
            @of_decide_eq_false (S.phi1 r v c t ≤ 0)
              ((S.phi1 r v c t).decidableLE 0)
              (neg.property.symm.trans hb)
          simp only [Bool.false_eq_true, if_false, if_neg hP, Method.link_bind,
            Method.link_ask, Method.ensures_bind]
          refine exactL_inl_of S (.add t lo) _ ?_
          intro zs
          dsimp only [opRval]
          have hs : zs.val = t + lo := by simpa using zs.property
          rw [hs]
          refine exactL_inl_of S (.const 2) _ ?_
          intro ztwo
          dsimp only [opRval]
          have htwo : ztwo.val = (2 : ℝ) := by simpa using ztwo.property
          rw [htwo]
          refine exactL_inl_of S (.div (t + lo) 2) _ ?_
          intro zt'
          dsimp only [opRval]
          have ht' : zt'.val = (t + lo) / 2 := by simpa using zt'.property
          rw [ht']
          exact ih ((t + lo) / 2)

-- Sketch: bind the two searches (`searchDownM_spec`, `searchUpM_spec`, the const replies are
-- 0 and 1), then `bisectM_spec` (its `DecidablePred` instance: use `Classical.decPred`, the
-- one in `respVal`; `bisect` does not depend on the instance up to `Subsingleton`, use
-- `congr`/`Subsingleton.elim` if needed).
/-- **Correctness at `ℝ`.** -/
theorem respM_spec (S : SaddleSystem) (r : Fin S.N → ℝ) (v : Fin S.p → ℝ) (c : Fin S.N)
    (hsingle : ∀ c', S.blk c' = S.blk c → c' = c) {ρ R : ℝ}
    (hR : R = S.blockRate r v (S.blk c))
    (hρ : ρ = H (r c) + (S.Mv (S.predict r v) c - S.mu * H (r c)) / R) (lo : ℝ)
    (nUp nDown nBis : ℕ) :
    ((respM c ρ R lo nUp nDown nBis).link (exactL S)).Ensures
      (fun y => y = respVal (S.phi1 r v c) lo nUp nDown nBis) := by
  unfold respM
  simp only [Method.link_bind, Method.link_ask, Method.ensures_bind]
  refine exactL_inl_of S (.const 0) _ ?_
  intro z0
  dsimp only [opRval]
  have h0 : z0.val = (0 : ℝ) := by simpa using z0.property
  rw [h0]
  refine exactL_inl_of S (.const 1) _ ?_
  intro z1
  dsimp only [opRval]
  have h1 : z1.val = (1 : ℝ) := by simpa using z1.property
  rw [h1]
  refine (searchDownM_spec S r v c hsingle hR hρ lo nDown 0).weaken ?_
  intro a ha
  subst a
  refine (searchUpM_spec S r v c hsingle hR hρ nUp 1).weaken ?_
  intro b hb
  subst b
  letI : DecidablePred (fun x => S.phi1 r v c x ≤ 0) := Classical.decPred _
  refine (bisectM_spec S r v c hsingle hR hρ nBis
    (searchDown (S.phi1 r v c) lo 0 nDown)
    (searchUp (S.phi1 r v c) 1 nUp)).weaken ?_
  intro y hy
  rw [hy]
  unfold respVal
  congr 1

-- Sketch: per search step at most `phiM` (hCost + fCost + 3) + 5 ≤ hCost + fCost + 8;
-- `phiM_within`, `bisectM_within` are in Impl/LocalBisect.lean (if `phiM_within` is private
-- there, re-prove it here); induction with `Within.bind`, `Method.within_ask`,
-- `Method.within_pure`, `Within.mono`.
/-- **Cost.** -/
theorem respM_within (hCost fCost : ℕ) (c : Fin N) (ρ R lo : V) (nUp nDown nBis : ℕ) :
    (respM c ρ R lo nUp nDown nBis).Within (lFee hCost fCost)
      (2 + (nUp + nDown + nBis) * (hCost + fCost + 8)) := by
  have hUp : ∀ (k : ℕ) (t : V),
      (searchUpM c ρ R k t).Within (lFee hCost fCost) (k * (hCost + fCost + 8)) := by
    intro k
    induction k with
    | zero =>
        intro t
        unfold searchUpM
        exact Method.within_pure t _
    | succ k ih =>
        intro t
        have htarget : (k + 1) * (hCost + fCost + 8) =
            (hCost + fCost + 3) + (1 + (1 + (3 + k * (hCost + fCost + 8)))) := by ring
        rw [htarget]
        unfold searchUpM
        change (phiM c ρ R t >>= fun p =>
          Method.ask (R := LRet V N) (.inl (.const 0)) >>= fun z =>
          Method.ask (R := LRet V N) (.inl (.le p z)) >>= fun (neg : Bool) =>
          if neg then Method.ask (R := LRet V N) (.inl (.const 2)) >>= fun two =>
            Method.ask (R := LRet V N) (.inl (.mul two t)) >>= fun t2 =>
            searchUpM c ρ R k t2
          else pure t).Within (lFee hCost fCost)
            ((hCost + fCost + 3) + (1 + (1 + (3 + k * (hCost + fCost + 8)))))
        refine (phiM_within hCost fCost c ρ R t).bind ?_
        intro p
        refine (Method.within_ask (R := LRet V N) (.inl (.const 0))
          (lFee hCost fCost)).bind ?_
        intro z
        refine (Method.within_ask (R := LRet V N) (.inl (.le p z))
          (lFee hCost fCost)).bind ?_
        intro neg
        cases neg
        · simp only [Bool.false_eq_true, if_false]
          exact Method.within_pure t _
        · simp only [if_true]
          refine ((Method.within_ask (R := LRet V N) (.inl (.const 2))
            (lFee hCost fCost)).bind ?_).mono
            (show 1 + (1 + k * (hCost + fCost + 8)) ≤
              3 + k * (hCost + fCost + 8) by omega)
          intro two
          refine (Method.within_ask (R := LRet V N) (.inl (.mul two t))
            (lFee hCost fCost)).bind ?_
          intro t2
          exact ih t2
  have hDown : ∀ (k : ℕ) (t : V),
      (searchDownM c ρ R lo k t).Within (lFee hCost fCost)
        (k * (hCost + fCost + 8)) := by
    intro k
    induction k with
    | zero =>
        intro t
        unfold searchDownM
        exact Method.within_pure t _
    | succ k ih =>
        intro t
        have htarget : (k + 1) * (hCost + fCost + 8) =
            (hCost + fCost + 3) + (1 + (1 + (3 + k * (hCost + fCost + 8)))) := by ring
        rw [htarget]
        unfold searchDownM
        change (phiM c ρ R t >>= fun p =>
          Method.ask (R := LRet V N) (.inl (.const 0)) >>= fun z =>
          Method.ask (R := LRet V N) (.inl (.le p z)) >>= fun (neg : Bool) =>
          if neg then pure t
          else Method.ask (R := LRet V N) (.inl (.add t lo)) >>= fun s =>
            Method.ask (R := LRet V N) (.inl (.const 2)) >>= fun two =>
            Method.ask (R := LRet V N) (.inl (.div s two)) >>= fun t' =>
            searchDownM c ρ R lo k t').Within (lFee hCost fCost)
            ((hCost + fCost + 3) + (1 + (1 + (3 + k * (hCost + fCost + 8)))))
        refine (phiM_within hCost fCost c ρ R t).bind ?_
        intro p
        refine (Method.within_ask (R := LRet V N) (.inl (.const 0))
          (lFee hCost fCost)).bind ?_
        intro z
        refine (Method.within_ask (R := LRet V N) (.inl (.le p z))
          (lFee hCost fCost)).bind ?_
        intro neg
        cases neg
        · simp only [Bool.false_eq_true, if_false]
          refine ((Method.within_ask (R := LRet V N) (.inl (.add t lo))
            (lFee hCost fCost)).bind ?_).mono
            (show 1 + (1 + (1 + k * (hCost + fCost + 8))) ≤
              3 + k * (hCost + fCost + 8) by omega)
          intro s
          refine (Method.within_ask (R := LRet V N) (.inl (.const 2))
            (lFee hCost fCost)).bind ?_
          intro two
          refine (Method.within_ask (R := LRet V N) (.inl (.div s two))
            (lFee hCost fCost)).bind ?_
          intro t'
          exact ih t'
        · simp only [if_true]
          exact Method.within_pure t _
  have htarget : 2 + (nUp + nDown + nBis) * (hCost + fCost + 8) =
      1 + (1 + (nDown * (hCost + fCost + 8) +
        (nUp * (hCost + fCost + 8) + nBis * (hCost + fCost + 8)))) := by ring
  rw [htarget]
  unfold respM
  change (Method.ask (R := LRet V N) (.inl (.const 0)) >>= fun zero =>
    Method.ask (R := LRet V N) (.inl (.const 1)) >>= fun one =>
    searchDownM c ρ R lo nDown zero >>= fun a =>
    searchUpM c ρ R nUp one >>= fun b =>
    bisectM c ρ R nBis a b).Within (lFee hCost fCost)
      (1 + (1 + (nDown * (hCost + fCost + 8) +
        (nUp * (hCost + fCost + 8) + nBis * (hCost + fCost + 8)))))
  refine (Method.within_ask (R := LRet V N) (.inl (.const 0))
    (lFee hCost fCost)).bind ?_
  intro zero
  refine (Method.within_ask (R := LRet V N) (.inl (.const 1))
    (lFee hCost fCost)).bind ?_
  intro one
  refine (hDown nDown zero).bind ?_
  intro a
  refine (hUp nUp one).bind ?_
  intro b
  exact bisectM_within hCost fCost c ρ R nBis a b

end BlockFlow.Impl
