import BlockFlow.Impl.Level.RationalPack
import BlockFlow.Impl.Level.RationalSigns
import BlockFlow.Impl.Level.RoundedNode
import BlockFlow.Impl.Repair.RationalSplit

/-!
# Rational represented level recursion

After deterministic scalar elimination, both packed-node methods ask
exactly the same fresh sign tape and return identical split masks.
All compact preparation, child lists, scratch updates and label merges
are shared structural data. Induction over the same public recursion
fuel therefore couples the actual finite level to the real one.
-/

namespace BlockFlow.Impl.Level

open Engine BlockFlow.Spec BlockFlow.Impl.PackedGraph BlockFlow.Gen.IncidentPack
open BlockFlow.Impl.CMGGame

variable {n m L : ℕ} {G : Digraph n m} {cuts : List (Finset (Fin n))}

-- Sketch: An equal result in the first coupled computation supplies
-- an identical value for both adaptive continuations.
theorem LevelLink.bind_eq {A B C : Type} {rep : B → C → Prop}
    {p : Method (Ret ℚ) A} {q : Method (Ret ℝ) A} (h : LevelLink Eq p q)
    {f : A → Method (Ret ℚ) B} {g : A → Method (Ret ℝ) C}
    (hk : ∀ a, LevelLink rep (f a) (g a)) : LevelLink rep (p >>= f) (q >>= g) :=
  h.bind (fun a b he => he ▸ hk a)

-- Sketch: Related degree preparation and total comparison make the
-- same zero-volume leaf decision.
theorem zeroWeightM_rat (G : Digraph n m) {c : Fin m → ℚ} {d : Fin m → ℝ}
    (hc : IndexedRep ScalarRep c d) (P : Fin n → ℕ) (parent : Fin n → Bool) :
    RatLink Eq (zeroWeightM G c P parent) (zeroWeightM G d P parent) := by
  unfold zeroWeightM
  refine (CMGPrep.weightsM_rat G hc P parent).bind fun a b hab => ?_
  exact (ratLink_const 0).bind fun z w hz => ratLink_le hab.total hz

-- Sketch: A zero-volume node has no sign calls. Otherwise both
-- methods consume the same tape, with related scalar split evaluations.
theorem roundedNodeCore_rat (G : Digraph n m) {c : Fin m → ℚ} {d : Fin m → ℝ}
    (hc : IndexedRep ScalarRep c d) (P : Fin n → ℕ) (parent : Fin n → Bool)
    {φ φ' ε ε' : _} (hφ : ScalarRep φ φ') (hε : ScalarRep ε ε') (T : ℕ)
    (r : ℚ → Method (OpRet ℚ) ℚ) (s : ℝ → Method (OpRet ℝ) ℝ)
    (hr : ∀ a b, ScalarRep a b → RatLink ScalarRep (r a) (s b))
    {game repair : FairCall ℚ n m} {game' repair' : FairCall ℝ n m}
    (hg : FairCall.RatRep game game') (hrepair : FairCall.RatRep repair repair') : LevelLink Eq
      (roundedNodeCore G c P parent φ ε T r game repair)
      (roundedNodeCore G d P parent φ' ε' T s game' repair') := by
  unfold roundedNodeCore
  refine (LevelLink.lift (zeroWeightM_rat G hc P parent)).bind_eq fun (done : Bool) => ?_
  cases done with
  | true => exact LevelLink.pure rfl
  | false =>
    exact (LevelLink.signs n T).bind_eq fun tape => LevelLink.lift
      (BlockFlow.Impl.Repair.roundedSplitM_rat G hc P parent hφ hε T r s hr hg hrepair tape)

/-- Local fair callbacks on the same compact discrete geometry. -/
def Providers.RatRep (calls : Providers ℚ n m) (calls' : Providers ℝ n m) : Prop :=
  ∀ {a k l : ℕ} (d : Data ℚ n m a k l),
    FairCall.RatRep (calls d).1 (calls' d.toReal).1 ∧ FairCall.RatRep (calls d).2 (calls' d.toReal).2

/-- Related local node programs for every compact parent. -/
def NodeCall.RatRep (node : NodeCall (Ret ℚ) ℚ n m) (node' : NodeCall (Ret ℝ) ℝ n m) : Prop :=
  ∀ {a k l : ℕ} (d : Data ℚ n m a k l), LevelLink Eq (node d) (node' d.toReal)

-- Sketch: The local geometry's vertices, graph and top labels are
-- identical, and the capacities cast pointwise.
theorem roundedConcreteNode_rat {φ φ' ε ε' : _} (hφ : ScalarRep φ φ') (hε : ScalarRep ε ε') (T : ℕ)
    (r : ℚ → Method (OpRet ℚ) ℚ) (s : ℝ → Method (OpRet ℝ) ℝ)
    (hr : ∀ a b, ScalarRep a b → RatLink ScalarRep (r a) (s b))
    {calls : Providers ℚ n m} {calls' : Providers ℝ n m} (hcalls : Providers.RatRep calls calls') :
    NodeCall.RatRep (roundedConcreteNode φ ε T r calls) (roundedConcreteNode φ' ε' T s calls') := by
  intro a k l d
  exact roundedNodeCore_rat d.geometry.graph (d.geometry.cap_toReal) d.geometry.labels
    (fun w => decide (w.val < a)) hφ hε T r s hr (hcalls d).1 (hcalls d).2

-- Sketch: Both recursive calls use the same fuel and parent list.
-- Casting the prepared geometry preserves dimensions and scratch;
-- the node link supplies an identical split and child lists.
-- Induction gives identical left/right label records and scratch.
theorem runM_rat (x : Input ℚ G cuts L) (node : NodeCall (Ret ℚ) ℚ n m)
    (node' : NodeCall (Ret ℝ) ℝ n m) (hnode : NodeCall.RatRep node node')
    (fuel : ℕ) (vs : List (Fin n)) (hn : vs.Nodup) (scratch : Scratch n) :
    LevelLink Eq (runM x node fuel vs hn scratch) (runM x.toReal node' fuel vs hn scratch) := by
  induction fuel generalizing vs scratch with
  | zero => exact LevelLink.pure rfl
  | succ fuel ih =>
    by_cases hv : vs.isEmpty
    · simp only [runM, hv, if_true]; exact LevelLink.pure rfl
    · simp only [runM, hv, Bool.false_eq_true, if_false]
      let prep := x.prepare vs hn scratch
      have hcall : LevelLink Eq (node prep.1.2) (node' (x.toReal.prepare vs hn scratch).1.2) := by
        rw [x.prepare_toReal]
        exact hnode prep.1.2
      refine hcall.bind_eq fun reply => ?_
      cases reply with
      | none => exact LevelLink.pure rfl
      | some s =>
        let kids := Children.ofData prep.1.2 (packedSize_ge hn) s (x.children_nodup vs hn scratch s)
        have he : x.toReal.children vs hn scratch s = kids := by
          rfl
        change LevelLink Eq (do
          let left ← runM x node fuel kids.left kids.left_nodup prep.2
          let right ← if s.recurRight then runM x node fuel kids.right kids.right_nodup left.2
            else pure (Labels.leaf kids.right, left.2)
          pure (Labels.merge left.1 right.1, right.2)) (do
          let left ← runM x.toReal node' fuel (x.toReal.children vs hn scratch s).left
            (x.toReal.children vs hn scratch s).left_nodup (x.toReal.prepare vs hn scratch).2
          let right ← if s.recurRight then
              runM x.toReal node' fuel (x.toReal.children vs hn scratch s).right
                (x.toReal.children vs hn scratch s).right_nodup left.2
            else pure (Labels.leaf (x.toReal.children vs hn scratch s).right, left.2)
          pure (Labels.merge left.1 right.1, right.2))
        rw [he, show (x.toReal.prepare vs hn scratch).2 = prep.2 from rfl]
        refine (ih kids.left kids.left_nodup prep.2).bind_eq fun l => ?_
        by_cases hr : s.recurRight
        · simp only [hr, if_true]
          exact (ih kids.right kids.right_nodup l.2).bind_eq fun _ => LevelLink.pure rfl
        · simp only [hr, if_false]
          exact LevelLink.pure rfl

-- Sketch: The top-level scatter is a pure function of the identical
-- root label records.
theorem levelM_rat (x : Input ℚ G cuts L) (node : NodeCall (Ret ℚ) ℚ n m)
    (node' : NodeCall (Ret ℝ) ℝ n m) (hnode : NodeCall.RatRep node node') (depth : ℕ) :
    LevelLink Eq (levelM x node depth) (levelM x.toReal node' depth) := by
  unfold levelM
  exact (runM_rat x node node' hnode depth (List.finRange n) _ (Scratch.empty n)).bind_eq fun _ => LevelLink.pure rfl

end BlockFlow.Impl.Level
