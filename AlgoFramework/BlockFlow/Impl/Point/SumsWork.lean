import BlockFlow.Impl.Point.Update
import BlockFlow.Impl.Point.PricePlan
import Engine.MethodComposeWork

/-!
# Measured arithmetic consumers of sparse update rows

Read each actual stored record and accumulate its opaque value
directly, avoiding a second unmetered mapped list of scalars.
All nonconstant loops reside in the measured fold.
-/

namespace BlockFlow.Impl.Point

open Engine BlockFlow.Spec

variable {V A : Type}

/-- Sum the values referenced by a supplied sparse row. -/
def sumWork (read : A → V) (xs : List A) : Method (OpRet V) (Charged V) :=
  Method.bindWork (Method.localWork 1 (l3a_const 0)) fun zero =>
    Method.foldWork (fun s x => Method.localWork 3 (l3a_add s (read x)))
      xs (Charged.free zero)

-- Sketch: Project the fold and identify the original mapped-list sum.
theorem sumWork_erase (read : A → V) (xs : List A) :
    Charged.value <$> sumWork read xs =
      (do let z ← l3a_const 0; (xs.map read).foldlM l3a_add z) := by
  simp only [sumWork, Method.bindWork_erase, Method.localWork_erase, Method.foldWork_erase,
    Charged.free_value, List.foldlM_map]

-- Sketch: The measured fold charges the indexed read and one loop
-- operation per visited record.
theorem sumWork_cost (read : A → V) (xs : List A) :
    (sumWork read xs).Ensures (fun z => z.cost ≤ 1 + 4 * xs.length) := by
  unfold sumWork
  refine Method.bindWork_cost _ _ 1 (4*xs.length) (Method.localWork_cost ..) ?_
  intro zero
  have h := Method.foldWork_cost (fun s x => Method.localWork 3 (l3a_add s (read x)))
    xs (Charged.free zero) (fun _ => 3) (fun _ _ => Method.localWork_cost ..)
  exact h.weaken fun _ hz => by simpa [Nat.mul_comm] using hz

variable {n m J L K : ℕ} (x : IpmIn V n m J L K)
variable [Inhabited V]

/-- One primal coordinate: use the same positivity test and
multiplicative update as the existing method. -/
def moveNumeric (t y : V) : Method (OpRet V) V := do
  let fac ← do
    let ht ← l3a_mul x.h t
    let one ← l3a_const (V := V) 1
    let s ← l3a_add one ht
    let zero ← l3a_const (V := V) 0
    let nonpos ← l3a_le s zero
    if nonpos then pure one else pure s
  l3a_mul y fac

/-- Indexed scalar weight at a split half-edge. -/
def weightRead (e : Fin (m + m)) : V :=
  if h : e.val < m then x.flow ⟨e.val,h⟩ else x.slack ⟨e.val-m, by omega⟩

/-- The cut coefficient charges its actual boundary sum. -/
def coefficientWork (a : Plan n m L) (v : Fin (L + J) → V) (k : Fin L) :
    Method (OpRet V) (Charged V) :=
  match x.cuts k with
  | [] => pure (Charged.pay 2 default)
  | _ :: _ => Method.bindWork (sumWork (weightRead x) (Buckets.row a.boundary k))
    (fun w => Method.localWork 4 (l3a_div (v (l3a_pCut k)) w))

/-- The projected cut coefficient computes the same boundary sum. -/
-- Sketch: Empty cuts return the fallback; all others use the
-- same scalar division after the measured row sum.
theorem coefficientWork_erase (a : Plan n m L) (v : Fin (L + J) → V) (k : Fin L) :
    Charged.value <$> coefficientWork x a v k =
      (match x.cuts k with
      | [] => pure default
      | _ :: _ => do
        let w ← l3a_const 0 >>= fun z =>
          ((Buckets.row a.boundary k).map (weightRead x)).foldlM l3a_add z
        l3a_div (v (l3a_pCut k)) w) := by
  unfold coefficientWork
  split
  · rfl
  · simp only [Method.bindWork_erase, sumWork_erase, Method.localWork_erase]

-- Sketch: Empty cuts cost a fixed tag; nonempty cuts use their row volume.
theorem coefficientWork_cost (a : Plan n m L) (v : Fin (L + J) → V) (k : Fin L) :
    (coefficientWork x a v k).Ensures (fun z =>
      z.cost ≤ 5 + 4 * (Buckets.row a.boundary k).length) := by
  unfold coefficientWork
  split
  · simp; omega
  · exact (Method.bindWork_cost _ _ _ _ (sumWork_cost (weightRead x) _)
      (fun _ => Method.localWork_cost 4 _)).weaken fun _ h => by omega

/-- Measured balance-price update from one transposed sparse row. -/
def balanceWork (a : Plan n m L) (q : Fin L → V) (ah : V) (w : Fin n) :
    Method (OpRet V) (Charged V) :=
  Method.bindWork (sumWork q (Buckets.row a.balance w)) fun s =>
    Method.localWork 4 (do let t ← l3a_mul ah s; l3a_add (x.yBal w) t)

-- Sketch: Erase the sparse sum and the fixed-size final arithmetic.
theorem balanceWork_erase (a : Plan n m L) (q : Fin L → V) (ah : V) (w : Fin n) :
    Charged.value <$> balanceWork x a q ah w =
      (do
        let s ← l3a_const 0 >>= fun z => ((Buckets.row a.balance w).map q).foldlM l3a_add z
        let t ← l3a_mul ah s
        l3a_add (x.yBal w) t) := by
  simp only [balanceWork, Method.bindWork_erase, sumWork_erase, Method.localWork_erase]

-- Sketch: Charge the balance row's visited cut indices.
theorem balanceWork_cost (a : Plan n m L) (q : Fin L → V) (ah : V) (w : Fin n) :
    (balanceWork x a q ah w).Ensures (fun z =>
      z.cost ≤ 5 + 4 * (Buckets.row a.balance w).length) :=
  (Method.bindWork_cost _ _ _ _ (sumWork_cost q _) (fun _ => Method.localWork_cost 4 _)).weaken
    fun _ h => by omega

/-- Measured capacity-price update from the two signed sparse rows. -/
def capWork (a : Plan n m L) (q : Fin L → V) (ah : V) (e : Fin m) :
    Method (OpRet V) (Charged V) :=
  Method.bindWork (sumWork q (Buckets.row a.plus e)) fun sp =>
  Method.bindWork (sumWork q (Buckets.row a.minus e)) fun sn =>
    Method.localWork 5 (do
      let diff ← l3a_sub sp sn
      let t ← l3a_mul ah diff
      l3a_add (x.yCap e) t)

-- Sketch: Each signed row produces the original sum, in order.
theorem capWork_erase (a : Plan n m L) (q : Fin L → V) (ah : V) (e : Fin m) :
    Charged.value <$> capWork x a q ah e =
      (do
        let sp ← l3a_const 0 >>= fun z => ((Buckets.row a.plus e).map q).foldlM l3a_add z
        let sn ← l3a_const 0 >>= fun z => ((Buckets.row a.minus e).map q).foldlM l3a_add z
        let diff ← l3a_sub sp sn
        let t ← l3a_mul ah diff
        l3a_add (x.yCap e) t) := by
  simp only [capWork, Method.bindWork_erase, sumWork_erase, Method.localWork_erase]

-- Sketch: Add both sparse sums and the constant final arithmetic.
theorem capWork_cost (a : Plan n m L) (q : Fin L → V) (ah : V) (e : Fin m) :
    (capWork x a q ah e).Ensures (fun z =>
      z.cost ≤ 7 + 4 * ((Buckets.row a.plus e).length + (Buckets.row a.minus e).length)) :=
  (Method.bindWork_cost _ _ _ _ (sumWork_cost q _) (fun _ =>
    Method.bindWork_cost _ _ _ _ (sumWork_cost q _) (fun _ => Method.localWork_cost 5 _))).weaken
      fun _ h => by omega

end BlockFlow.Impl.Point
