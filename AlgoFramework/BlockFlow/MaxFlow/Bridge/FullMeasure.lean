import BlockFlow.MaxFlow.Bridge.SearchMeasure

/-!
# Whole installed structural measurement

The single compiled front result supplies the normalized graph,
scope and controller constants. The measured search executes the
actual seed, numerical refinement and hierarchy implementations.
The proposed witness is converted to original-edge words and
checked by the same gated final routine. The structural meter
covers the wrapper and all numerical/hierarchy record visits;
the compiled front, seed and return functions retain their
separate machine-time theorems.
-/

namespace BlockFlow.MaxFlow.Input

open Engine BlockFlow.Spec BlockFlow.Gen BlockFlow.Impl BlockFlow.Impl.Services
open BlockFlow.Impl.Settings BlockFlow.Ipm.Driver

variable (P : Input) {V : Type} [Inhabited V]

/-- The one-time compact graph decode, scope/header reads, original
proposal serialization and final return gate scans. -/
def driverWrapperBill (m : ℕ) : ℕ := 64 * (m + 1)

/-- Execute the entire measured driver with its actual front,
seed and final-return functions. -/
def fullMeasuredInstalledM (s : Stages) (a hCost k : ℕ) (g : Check.Graph) :
    Method (Services.Reply V) (Charged Return.Output) :=
  let z := s.front g
  let t := serviceScope z
  match readGraph z.1.1 with
  | none => pure ⟨(0, 0, [], [], []), driverWrapperBill (Pack.count g)⟩
  | some Q => do
    let b := z.2.2.2.2.1
    let limit := Q.dispatchFee k b * pairBits (a + 2) b
    let out ← Q.fullMeasuredSearch (a + 2) limit t hCost k z.2 s.make
    pure ⟨Return.gated s.finish z.2.2.1 g (Q.sendFlow out.value),
      out.cost + driverWrapperBill (Pack.count g)⟩

-- Sketch: The same front result is consumed. Erase the actual
-- measured search, then substitute its equality with the original
-- callSearch supplied by the deterministic seed function.
theorem fullMeasuredInstalledM_value (s : Stages) (a hCost k : ℕ) (g : Check.Graph) :
    Charged.value <$> fullMeasuredInstalledM (V := V) s a hCost k g =
      installedM s (withEagerHierarchy (a + 2) (settingsM (V := V) (a + 2))) a hCost k g := by
  unfold fullMeasuredInstalledM installedM
  dsimp only
  cases hh : readGraph (s.front g).1.1 with
  | none => rfl
  | some Q =>
    dsimp only
    rw [← bind_pure_comp, bind_assoc]
    simp only [pure_bind]
    rw [bind_pure_comp]
    let finish := fun out : Option (Proposal Q.m) =>
      Return.gated s.finish (s.front g).2.2.1 g (Q.sendFlow out)
    change (fun x => finish (Charged.value x)) <$> Q.fullMeasuredSearch _ _ _ _ _ _ _ = _
    rw [← Functor.map_map Charged.value finish, Q.fullMeasuredSearch_value, middleM, Q.callSearch_eq]
    rfl

-- Sketch: A normalized front result is a positive-dimension
-- public scope. Its checked seed table has the correct reduced
-- length at every midpoint. Add the final wrapper charge.
theorem fullMeasuredInstalledM_work (s : Stages) (hs : s.Valid) (a hCost k : ℕ)
    (hc : 1 ≤ hCost) :
    (fullMeasuredInstalledM (V := V) s a hCost k (Check.graph P)).Ensures (fun out =>
      out.cost ≤ P.normalized.searchStructuralFee (a + 2) (P.normalized.binaryLimit (a + 2) k)
        P.normalized.scope k (Front.expected P.normalized) + driverWrapperBill P.m) := by
  let Q := P.normalized
  let h := Front.expected Q
  let t := Q.scope
  let b := scaleBits Q.decisionScale
  let limit := Q.dispatchFee k b * pairBits (a + 2) b
  have hl : Q.binaryLimit (a + 2) k = limit := by
    unfold binaryLimit
    rw [Q.bitsPlan_eq _ Q.capacities_eq]
  have hm : 0 < t.m := by change 0 < Q.redEdges; unfold redEdges; omega
  have he : 1 ≤ t.ell := scaleBits_pos Q.decisionScale_two_le
  have hmake : ∀ q, (s.make (Check.graph Q, q)).1.length = Q.redEdges :=
    fun q => ((hs.make (Check.graph Q, q)).2 Q P.normalized_positive rfl).length
  have hf := hs.front (Check.graph P)
  simp only [fullMeasuredInstalledM, P.serviceScope_eq hs, P.readGraph_pack _ hf.1,
    hf.2.2 P rfl, Pack.count_graph, Method.ensures_bind]
  rw [hl]
  exact (Q.fullMeasuredSearch_work (a + 2) limit t hCost k h s.make hmake hc he hm).weaken
    (fun _ ho => (Method.ensures_pure _ _).mpr (Nat.add_le_add_right ho _))

end BlockFlow.MaxFlow.Input
