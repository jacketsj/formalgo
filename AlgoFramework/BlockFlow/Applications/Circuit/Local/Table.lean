import BlockFlow.Applications.Circuit.Local.Layout
import BlockFlow.Gen.BinaryRounding.IntegerPlan

/-! # Prepared local circuits

Materialize the locally reindexed DAG of every cost block exactly
once. The heterogeneous circuit rows carry their local dimensions;
lookup uses the stored vector and an erased width equality. Later
oracle calls use this table without rebuilding any DAG or input
rank table. -/
namespace BlockFlow.Applications.Circuit.Local
open Engine BlockFlow.Gen.BinaryRounding BlockFlow.Ipm.Nonlinear.CostTable Finset

variable {J K : Nat} {L : Layout J K} {key : Fin J→Fin K}

abbrev CircuitRow := Σ k : Nat,Circuit k

structure Table (L : Layout J K) where
  rows : Vector CircuitRow K
  sized : ∀ B,(vectorFn rows B).1=width L B

/-- A single stored circuit lookup. Width transport is erased. -/
def Table.get (T : Table L) (B : Fin K) : Circuit (width L B) :=
  cast (congrArg Circuit (T.sized B)) (vectorFn T.rows B).2

private def seed : CircuitRow := ⟨0,⟨1,.snoc .empty (.constant 0 (by norm_num)),⟨0,by decide⟩⟩⟩

def circuitRowPlan (h : Valid L key) (ranks : Vector Nat J) (hr : RankRep L ranks)
    (C : ∀ B,BlockCost key B) (B : Fin K) : Charged CircuitRow :=
  (localize h ranks hr B (C B)).map (fun c=>⟨width L B,c⟩)

/-- Actual static precomputation of the entire circuit table. -/
def tablePlan (h : Valid L key) (ranks : Vector Nat J) (hr : RankRep L ranks)
    (C : ∀ B,BlockCost key B) : Charged (Table L) :=
  let a := vectorPlan (circuitRowPlan h ranks hr C) seed
  ⟨⟨a.value,by
      intro B
      change (vectorFn a.value B).1=_
      dsimp only [a]
      rw [vectorPlan_value]
      simp [vectorFn,circuitRowPlan]⟩,a.cost⟩

private theorem row_cast_eq (a : CircuitRow) (k : Nat) (c : Circuit k)
    (hs : a.1=k) (he : a=⟨k,c⟩) : cast (congrArg Circuit hs) a.2=c := by
  subst a
  rfl

-- Sketch: The stored circuit at B was exactly localize's result.
-- The proof of its stored width is propositionally irrelevant.
theorem tablePlan_get (h : Valid L key) (ranks : Vector Nat J) (hr : RankRep L ranks)
    (C : ∀ B,BlockCost key B) (B : Fin K) :
    (tablePlan h ranks hr C).value.get B=(localize h ranks hr B (C B)).value := by
  have he : vectorFn (tablePlan h ranks hr C).value.rows B=⟨width L B,(localize h ranks hr B (C B)).value⟩ := by
    unfold tablePlan
    dsimp only
    rw [vectorPlan_value]
    simp [vectorFn,circuitRowPlan]
  exact row_cast_eq _ _ _ ((tablePlan h ranks hr C).value.sized B) he

private theorem vectorFill_cost_sum {A : Type} (f : Fin K→Charged A) (es : List (Fin K)) (v : Vector A K) :
    (vectorFill f es v).cost=(es.map fun e=>(f e).cost+2).sum := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih => simp [vectorFill,ih,add_assoc]

-- Sketch: Charge each actual local DAG conversion once and each
-- stored row write once, with one vector allocation. The price
-- is linear in the original topology size plus the block count.
theorem tablePlan_cost (h : Valid L key) (ranks : Vector Nat J) (hr : RankRep L ranks)
    (C : ∀ B,BlockCost key B) : (tablePlan h ranks hr C).cost ≤ 6*(∑ B,(C B).circuit.size)+4*K := by
  unfold tablePlan vectorPlan
  simp only [Charged.thenDo_cost,Charged.pay_cost,Charged.pay_value,vectorFill_cost_sum,
    Buckets.sum_finRange,circuitRowPlan,Charged.map_cost,localize_cost,sum_add_distrib,sum_const,card_univ,Fintype.card_fin]
  rw [← Finset.mul_sum]
  simp only [nsmul_eq_mul,Nat.cast_id]
  omega

end BlockFlow.Applications.Circuit.Local
