import BlockFlow.Impl.Build.Gather
import Engine.MethodComposeWork

/-!
# Measured residual vectors and initial block sums

The input layout supplies actual incidence and group membership lists.
Their tail-first sums visit each list cell once, including inactive
incidences. The coefficient and residual array writes use the generic
measured gather. Initial block sums update one indexed vector slot
per supplied coordinate.
-/

namespace BlockFlow.Impl.Build

open Engine BlockFlow.Spec

variable {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)

/-- Tail-first inflow scan, charging each endpoint test and accumulator
update independently of whether it issues a scalar request. -/
def inflowWork (v : Fin n) (zero : V) : List (Fin m) → Method (OpRet V) (Charged V)
  | [] => pure (Charged.free zero)
  | e :: es => do
    let rest ← inflowWork v zero es
    let z ← l3a_sumInflowList x v rest.value [e]
    pure ⟨z, rest.cost + 5⟩

-- Sketch: Split the original list at its head and substitute the
-- measured recursive sum value.
theorem inflowWork_erase (v : Fin n) (zero : V) (es : List (Fin m)) :
    Charged.value <$> inflowWork x v zero es = l3a_sumInflowList x v zero es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [inflowWork, l3a_sumInflowList, ← bind_pure_comp, bind_assoc, pure_bind]
    rw [← ih]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    congr 1
    funext z
    exact bind_pure _

-- Sketch: Every head pays its fixed local fee after the tail.
theorem inflowWork_cost (v : Fin n) (zero : V) (es : List (Fin m)) :
    (inflowWork x v zero es).Ensures (fun z => z.cost ≤ 5 * es.length) := by
  induction es with
  | nil => simp [inflowWork]
  | cons e es ih =>
    simp only [inflowWork, Method.ensures_bind, List.length_cons]
    exact ih.weaken fun z hz => Method.any_reply _ _ fun _ => by
      simp only [Method.ensures_pure]
      omega

/-- The balancing residual uses the metered input incidence sum. -/
def resBalWork (zero : V) (v : Fin n) : Method (OpRet V) (Charged V) :=
  Method.bindWork (inflowWork x v zero (x.inc v))
    (fun s => Method.localWork 3 (l3a_sub s (x.sDemand v)))

-- Sketch: Substitute the inflow projection and bounded scalar subtraction.
theorem resBalWork_erase (zero : V) (v : Fin n) :
    Charged.value <$> resBalWork x zero v = l3a_resBalVertex x zero v := by
  simp only [resBalWork, Method.bindWork_erase, inflowWork_erase, Method.localWork_erase,
    l3a_resBalVertex]

-- Sketch: Add the local residual subtraction charge.
theorem resBalWork_cost (zero : V) (v : Fin n) :
    (resBalWork x zero v).Ensures (fun z => z.cost ≤ 5 * (x.inc v).length + 3) :=
  Method.bindWork_cost _ _ _ _ (inflowWork_cost x v zero _) (fun _ => Method.localWork_cost ..)

/-- Tail-first scan of a supplied load-group membership list. -/
def membersWork (zero : V) : List (Fin m) → Method (OpRet V) (Charged V)
  | [] => pure (Charged.free zero)
  | e :: es => do
    let rest ← membersWork zero es
    let z ← l3a_Pmembers x rest.value [e]
    pure ⟨z, rest.cost + 4⟩

-- Sketch: Each head issues the same multiplication and addition.
theorem membersWork_erase (zero : V) (es : List (Fin m)) :
    Charged.value <$> membersWork x zero es = l3a_Pmembers x zero es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [membersWork, l3a_Pmembers, ← bind_pure_comp, bind_assoc, pure_bind]
    rw [← ih]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    congr 1

-- Sketch: The membership scan pays the constant local head fee.
theorem membersWork_cost (zero : V) (es : List (Fin m)) :
    (membersWork x zero es).Ensures (fun z => z.cost ≤ 4 * es.length) := by
  induction es with
  | nil => simp [membersWork]
  | cons e es ih =>
    simp only [membersWork, Method.ensures_bind, List.length_cons]
    exact ih.weaken fun z hz => Method.any_reply _ _ fun _ => by
      simp only [Method.ensures_pure]
      omega

/-- The load residual subtracts the measured membership sum. -/
def resLoadWork (zero : V) (j : Fin J) : Method (OpRet V) (Charged V) :=
  Method.bindWork (membersWork x zero (x.members j))
    (fun s => Method.localWork 3 (l3a_sub (x.load j) s))

-- Sketch: Erase the group membership scan and final subtraction.
theorem resLoadWork_erase (zero : V) (j : Fin J) :
    Charged.value <$> resLoadWork x zero j = l3a_resLoadVertex x zero j := by
  simp only [resLoadWork, Method.bindWork_erase, membersWork_erase, Method.localWork_erase,
    l3a_resLoadVertex]

-- Sketch: Charge one final input residual read and subtraction.
theorem resLoadWork_cost (zero : V) (j : Fin J) :
    (resLoadWork x zero j).Ensures (fun z => z.cost ≤ 4 * (x.members j).length + 3) :=
  Method.bindWork_cost _ _ _ _ (membersWork_cost x zero _) (fun _ => Method.localWork_cost ..)

variable {N q : ℕ}

/-- One indexed sum slot is read, added, and replaced per coordinate. -/
def blocksItemWork (block : Fin N → Fin q) (vals : Fin N → V)
    (a : Vector V q) (c : Fin N) : Method (OpRet V) (Charged (Vector V q)) := do
  let v ← l3a_add a[(block c).val] (vals c)
  pure (Charged.pay 4 (a.set (block c).val v))

/-- The complete initial block sum with a shared vector seed. -/
def blocksWork (block : Fin N → Fin q) (vals : Fin N → V) (zero : V) :
    Method (OpRet V) (Charged (Fin q → V)) :=
  (Charged.map Method.readVector) <$>
    Method.foldWork (blocksItemWork block vals) (List.finRange N)
      (Charged.pay (N + q) (Vector.replicate q zero))

-- Sketch: Each item callback is the same addition and indexed write.
theorem blocksWork_erase (block : Fin N → Fin q) (vals : Fin N → V) (zero : V) :
    Charged.value <$> blocksWork block vals zero =
      blocks block vals (List.finRange N) (Vector.replicate q zero) := by
  rw [blocksWork, Functor.map_map]
  have he := Method.foldWork_erase (blocksItemWork block vals) (List.finRange N)
    (Charged.pay (N+q) (Vector.replicate q zero))
  change (Method.readVector ∘ Charged.value) <$> Method.foldWork (blocksItemWork block vals)
    (List.finRange N) (Charged.pay (N+q) (Vector.replicate q zero)) = _
  have hm : Method.readVector <$> (Charged.value <$> Method.foldWork (blocksItemWork block vals)
      (List.finRange N) (Charged.pay (N+q) (Vector.replicate q zero))) =
      (Method.readVector ∘ Charged.value) <$> Method.foldWork (blocksItemWork block vals)
        (List.finRange N) (Charged.pay (N+q) (Vector.replicate q zero)) := by
    rw [Functor.map_map]
    rfl
  rw [← hm, he]
  simp only [blocks, blocksItemWork, ← bind_pure_comp, Charged.pay_value, bind_assoc, pure_bind]

-- Sketch: The fold adds five local steps per coordinate plus
-- the initial vector and index enumeration.
theorem blocksWork_cost (block : Fin N → Fin q) (vals : Fin N → V) (zero : V) :
    (blocksWork block vals zero).Ensures (fun z => z.cost ≤ 6 * N + q) := by
  rw [blocksWork, Method.ensures_map]
  have h := Method.foldWork_cost (blocksItemWork block vals) (List.finRange N)
    (Charged.pay (N+q) (Vector.replicate q zero)) (fun _ => 4)
    (fun a c => by
      unfold blocksItemWork
      rw [Method.ensures_bind]
      exact Method.any_reply _ _ (fun _ => le_rfl))
  exact h.weaken fun z hz => by
    simp at hz
    simp only [Charged.map_cost]
    omega

end BlockFlow.Impl.Build
