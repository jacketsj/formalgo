import BlockFlow.Impl.Runtime.Trim
import BlockFlow.Impl.Build.InputWork
import BlockFlow.Impl.Build.DataWork

/-!
# Measured trimming of the actual group lists

Each multiplier scan follows precisely the original scalar bisection.
The measured group gather uses indexed storage, and repeated
bisection evaluations visit only the actual group member lists.
The adjusted flow is a single measured indexed gather.
-/

namespace BlockFlow.Impl.Runtime

open Engine BlockFlow.Spec BlockFlow.Rbcd BlockFlow.Algo

variable {V : Type} [Inhabited V] {n m J K L : ℕ} (x : IpmIn V n m J L K)

/-- Evaluate the trimming fraction sum by the same tail recursion,
charging every visited member cell. -/
def phiWork (l : V) : List (Fin m) → Method (OpRet V) (Charged V)
  | [] => Method.localWork 1 (l3a_const 0)
  | e :: es => do
    let p ← l3a_mul (x.coeff e) (x.flow e)
    let lp ← l3a_mul l p
    let one ← l3a_const 1
    let den ← l3a_add one lp
    let term ← l3a_div p den
    let r ← phiWork l es
    let out ← l3a_add term r.value
    pure ⟨out,r.cost+8⟩

-- Sketch: Project the charged scalar constant.
theorem phiWork_nil (l : V) :
    Charged.value <$> phiWork x l [] = l3a_const 0 :=
  Method.localWork_erase ..

-- Sketch: Project the recursive sum while retaining the request order.
theorem phiWork_cons (l : V) (e : Fin m) (es : List (Fin m)) :
    Charged.value <$> phiWork x l (e::es) = (do
    let p ← l3a_mul (x.coeff e) (x.flow e)
    let lp ← l3a_mul l p
    let one ← l3a_const 1
    let den ← l3a_add one lp
    let term ← l3a_div p den
    let r ← Charged.value <$> phiWork x l es
    l3a_add term r) := by
  simp only [phiWork, ←bind_pure_comp, bind_assoc, pure_bind, bind_pure]

-- Sketch: Each member issues constant-size local loads and one
-- arithmetic head calculation before its tail.
theorem phiWork_cost (l : V) (es : List (Fin m)) :
    (phiWork x l es).Ensures (fun z => z.cost ≤ 1+8*es.length) := by
  induction es with
  | nil => exact Method.localWork_cost ..
  | cons e es ih =>
    simp only [phiWork, Method.ensures_bind, List.length_cons]
    iterate 5
      apply Method.any_reply
      intro _
    refine ih.weaken ?_
    intro r hr
    exact Method.any_reply _ _ fun _ => by simp only [Method.ensures_pure]; omega

/-- The actual public-depth bisection, accumulating the measured
charge of each new fraction sum. -/
def bisectWork (es : List (Fin m)) (th : V) :
    ℕ → V → V → Method (OpRet V) (Charged V)
  | 0, _, hi => pure (Charged.pay 1 hi)
  | nb+1, lo, hi => do
    let s ← l3a_add lo hi
    let two ← l3a_const 2
    let mid ← l3a_div s two
    let pm ← phiWork x mid es
    let b ← l3a_le pm.value th
    let r ← match b with
      | true => bisectWork es th nb lo mid
      | false => bisectWork es th nb mid hi
    pure ⟨r.value, pm.cost+r.cost+5⟩

-- Sketch: The base interval returns the same upper endpoint.
theorem bisectWork_zero (es : List (Fin m)) (th lo hi : V) :
    Charged.value <$> bisectWork x es th 0 lo hi = pure hi := rfl

-- Sketch: Erase the measured fraction sum and the recursively
-- selected interval after the same comparison.
theorem bisectWork_succ (es : List (Fin m)) (th : V) (nb : ℕ) (lo hi : V) :
    Charged.value <$> bisectWork x es th (nb+1) lo hi = (do
    let s ← l3a_add lo hi
    let two ← l3a_const 2
    let mid ← l3a_div s two
    let pm ← Charged.value <$> phiWork x mid es
    let b ← l3a_le pm th
    match b with
    | true => Charged.value <$> bisectWork x es th nb lo mid
    | false => Charged.value <$> bisectWork x es th nb mid hi) := by
  simp only [bisectWork, ←bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext s
  congr 1
  funext t
  congr 1
  funext mid
  congr 1
  funext pm
  congr 1
  funext b
  cases b <;> simp only [bind_assoc, pure_bind] <;> rfl

/-- Every bisection path has cost bounded by its public depth times
the supplied group member count, including early terminal fuel. -/
-- Sketch: Charge one measured fraction sum and the constant
-- interval arithmetic per successor step.
theorem bisectWork_cost (es : List (Fin m)) (th : V) (nb : ℕ) (lo hi : V) :
    (bisectWork x es th nb lo hi).Ensures (fun z =>
      z.cost ≤ 1+nb*(6+8*es.length)) := by
  induction nb generalizing lo hi with
  | zero => simp [bisectWork]
  | succ nb ih =>
    rw [show (nb+1)*(6+8*es.length) = nb*(6+8*es.length)+(6+8*es.length) by ring]
    simp only [bisectWork, Method.ensures_bind]
    iterate 3
      apply Method.any_reply
      intro _
    rename_i mid
    refine (phiWork_cost x mid es).weaken ?_
    intro pm hp
    apply Method.any_reply
    intro b
    cases b
    · simp only [Method.ensures_bind]
      refine (ih mid hi).weaken ?_
      intro r hr
      simp only [Method.ensures_pure]
      omega
    · simp only [Method.ensures_bind]
      refine (ih lo mid).weaken ?_
      intro r hr
      simp only [Method.ensures_pure]
      omega

/-- Execute the measured initial load test; on a nonzero multiplier
branch invoke the measured bisection. -/
def groupTrimWork (j : Fin J) (nb : ℕ) : Method (OpRet V) (Charged V) := do
  let zero ← l3a_const 0
  let c3 ← l3a_const 3
  let z := x.load j
  let th ← l3a_mul c3 z
  let Pval ← Build.membersWork x zero (x.members j)
  let test ← l3a_le Pval.value th
  match test with
  | true => pure ⟨zero, Pval.cost+5⟩
  | false =>
    let kq ← l3a_const (x.groupSize j : ℚ)
    let hi ← l3a_div kq z
    let r ← bisectWork x (x.members j) th nb zero hi
    pure ⟨r.value, Pval.cost+r.cost+8⟩

-- Sketch: Substitute the measured membership sum's erased value
-- and erase the conditional bisection continuation.
theorem groupTrimWork_erase (j : Fin J) (nb : ℕ) :
    Charged.value <$> groupTrimWork x j nb = (do
      let zero ← l3a_const 0
      let c3 ← l3a_const 3
      let z := x.load j
      let th ← l3a_mul c3 z
      let Pval ← l3a_Pmembers x zero (x.members j)
      let test ← l3a_le Pval th
      match test with
      | true => pure zero
      | false =>
        let kq ← l3a_const (x.groupSize j : ℚ)
        let hi ← l3a_div kq z
        Charged.value <$> bisectWork x (x.members j) th nb zero hi) := by
  simp only [groupTrimWork, ←bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext zero
  congr 1
  funext c3
  congr 1
  funext th
  rw [← Build.membersWork_erase x zero (x.members j)]
  simp only [←bind_pure_comp, bind_assoc, pure_bind]
  congr 1
  funext Pval
  congr 1
  funext test
  cases test
  · simp only [bind_assoc,pure_bind]
  · rfl

-- Sketch: The initial list scan plus at most nb bisection scans
-- dominate both possible comparison branches.
theorem groupTrimWork_cost (j : Fin J) (nb : ℕ) :
    (groupTrimWork x j nb).Ensures (fun z =>
      z.cost ≤ 4*(x.members j).length+9+nb*(6+8*(x.members j).length)) := by
  simp only [groupTrimWork, Method.ensures_bind]
  iterate 3
    apply Method.any_reply
    intro _
  rename_i zero c3 th
  refine (Build.membersWork_cost x zero (x.members j)).weaken ?_
  intro Pval hp
  apply Method.any_reply
  intro test
  cases test
  · simp only [Method.ensures_bind]
    apply Method.any_reply
    intro kq
    apply Method.any_reply
    intro hi
    refine (bisectWork_cost x (x.members j) th nb zero hi).weaken ?_
    intro r hr
    simp only [Method.ensures_pure]
    omega
  · simp only [Method.ensures_pure]
    omega

/-- Gather the measured trim parameters into a physical vector. -/
def trimLamWork (nb : ℕ) : Method (OpRet V) (Charged (Fin J → V)) :=
  Method.gatherWork (fun j => groupTrimWork x j nb) default

/-- Value projection recovers the old trimming request tree. -/
-- Sketch: The three projected callbacks satisfy the public
-- characterization of the original recursive method.
theorem trimLamWork_erase (nb : ℕ) :
    Charged.value <$> trimLamWork x nb = trimLamM x nb := by
  rw [trimLamWork, Method.gatherWork_default_erase, Method.gather,
    Build.gatherFrom_eq]
  rw [trimLamM_of_recursors x nb
    (fun l es => Charged.value <$> phiWork x l es)
    (fun es th k lo hi => Charged.value <$> bisectWork x es th k lo hi)
    (fun j k => Charged.value <$> groupTrimWork x j k)
    (phiWork_nil x) (phiWork_cons x) (bisectWork_zero x) (bisectWork_succ x)
    (groupTrimWork_erase x)]
  congr 1
  funext j
  simp [Method.readVector]

/-- The complete trim work scales with the actual membership count,
public depth and number of groups. -/
-- Sketch: Sum the group bounds over the actual gathered positions.
theorem trimLamWork_cost (nb : ℕ) :
    (trimLamWork x nb).Ensures (fun z =>
      z.cost ≤ (4+8*nb)*Build.memberVolume x + (13+6*nb)*J + 1) := by
  have h := Method.gatherWork_cost (fun j => groupTrimWork x j nb) default
    (fun j => 4*(x.members j).length+9+nb*(6+8*(x.members j).length))
    (fun j => groupTrimWork_cost x j nb)
  refine h.weaken ?_
  intro z hz
  have he (j : Fin J) : 4*(x.members j).length+9+nb*(6+8*(x.members j).length) =
      (4+8*nb)*(x.members j).length+(9+6*nb) := by ring
  simp_rw [he] at hz
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
  change z.cost ≤ 4*J+1+((4+8*nb)*Build.memberVolume x+J*(9+6*nb)) at hz
  exact hz.trans_eq (by ring)

end BlockFlow.Impl.Runtime
