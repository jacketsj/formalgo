import Engine.Library.FiberPlan
import BlockFlow.Gen.BinaryRounding.IntegerPlan
import Mathlib.Data.List.NodupEquivFin

/-! # Sparse materialized local block layout

The original group indices are scattered into their cost blocks
once. Each resulting row is stored as its own sized indexed
vector, so every later local entry is a constant-size lookup.
The preparation fee counts the original scatter and the visits
needed to materialize the rows, including empty blocks. -/
namespace BlockFlow.Ipm.Nonlinear.CostTable
open Engine Engine.Library BlockFlow.Gen.BinaryRounding Finset

variable {J K : Nat}

abbrev Row (J : Nat) := Σ k : Nat, Vector (Fin J) k
abbrev Layout (J K : Nat) := Vector (Row J) K

def width (L : Layout J K) (B : Fin K) : Nat := (vectorFn L B).1

def slot (L : Layout J K) (B : Fin K) (l : Fin (width L B)) : Fin J :=
  vectorFn (vectorFn L B).2 l

/-- The local rows are disjoint and enumerate all original
coordinates of the specified block, with no repetitions. -/
structure Valid (L : Layout J K) (key : Fin J→Fin K) : Prop where
  belongs : ∀ B l,key (slot L B l)=B
  injective : ∀ B,Function.Injective (slot L B)
  covers : ∀ j,∃ l : Fin (width L (key j)),slot L (key j) l=j

/-- Materialize one stable list as a sized indexed vector. -/
def rowOfList (xs : List (Fin J)) : Row J :=
  let a := xs.toArray
  ⟨a.size,⟨a,rfl⟩⟩

def rowsOf (key : Fin J→Fin K) : Layout J K :=
  (Fibers.rows key).map rowOfList

/-- Preparation visits each grouped row once. The local charge
accounts for row traversal, vector materialization and metadata. -/
def rowPlan (xs : List (Fin J)) : Charged (Row J) :=
  let a := rowOfList xs
  Charged.pay (3*a.1+2) a

def preparePlan (key : Fin J→Fin K) : Charged (Layout J K) :=
  (Fibers.rowsPlan key).thenDo fun a=>
    vectorPlan (fun B=>rowPlan (Buckets.row a B)) ⟨0,#v[]⟩

-- Sketch: The per-index plan materializes each original stable
-- bucket as a vector. The frozen fiber scatter supplies the same
-- bucket order as the mathematical layout.
theorem preparePlan_value (key : Fin J→Fin K) : (preparePlan key).value=rowsOf key := by
  simp only [preparePlan,Charged.thenDo_value,Fibers.rowsPlan_value,vectorPlan_value,rowPlan,Charged.pay_value]
  apply Vector.ext
  intro B hB
  simp [rowsOf,Buckets.row]

theorem rowOfList_width (xs : List (Fin J)) : (rowOfList xs).1=xs.length := by
  simp [rowOfList]

theorem rowOfList_list (xs : List (Fin J)) : (rowOfList xs).2.toList=xs := by
  simp [rowOfList,Vector.toList]

theorem rows_width (key : Fin J→Fin K) (B : Fin K) :
    width (rowsOf key) B=(Buckets.row (Fibers.rows key) B).length := by
  unfold width rowsOf vectorFn
  rw [Vector.getElem_map]
  exact rowOfList_width _

theorem rows_list (key : Fin J→Fin K) (B : Fin K) :
    (vectorFn (rowsOf key) B).2.toList=Buckets.row (Fibers.rows key) B := by
  have he : vectorFn (rowsOf key) B=rowOfList (Buckets.row (Fibers.rows key) B) := by
    unfold rowsOf vectorFn Buckets.row
    rw [Vector.getElem_map]
  rw [he]
  exact rowOfList_list _

-- Sketch: Each row is the stable, duplicate-free fiber of its
-- global key, and membership becomes a valid vector position.
theorem rows_valid (key : Fin J→Fin K) : Valid (rowsOf key) key := by
  constructor
  · intro B l
    apply (Fibers.mem key B _).mp
    rw [← rows_list key B]
    exact List.getElem_mem (l:= (vectorFn (rowsOf key) B).2.toList) (n:=l.val) (by simpa [width] using l.isLt)
  · intro B a b hab
    let v := (vectorFn (rowsOf key) B).2
    have hnd : v.toList.Nodup := by rw [rows_list key B]; exact Fibers.nodup key B
    have ha : a.val<v.toList.length := by simpa [v,width] using a.isLt
    have hb : b.val<v.toList.length := by simpa [v,width] using b.isLt
    have he : v.toList[a.val]=v.toList[b.val] := by
      rw [Vector.getElem_toList,Vector.getElem_toList]
      exact hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp he)
  · intro j
    have hj : j∈(vectorFn (rowsOf key) (key j)).2.toList := by
      rw [rows_list key]
      exact (Fibers.mem key _ _).mpr rfl
    obtain ⟨l,hl⟩ := List.mem_iff_get.mp hj
    let v := (vectorFn (rowsOf key) (key j)).2
    have hb : l.val<width (rowsOf key) (key j) := by simpa [v,width] using l.isLt
    refine ⟨⟨l.val,hb⟩,?_⟩
    calc
      _ = v.toList.get l := by rw [List.get_eq_getElem,Vector.getElem_toList]; rfl
      _ = j := hl

-- Sketch: The row bijections together form one bijection from
-- the disjoint union of all local positions to the original groups.
theorem width_sum {L : Layout J K} {key : Fin J→Fin K} (h : Valid L key) :
    (∑ B,width L B)=J := by
  let f : (Σ B : Fin K,Fin (width L B))→Fin J := fun p=>slot L p.1 p.2
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨B,l⟩ ⟨B',l'⟩ he
      have hB : B=B' := (h.belongs B l).symm.trans ((congrArg key he).trans (h.belongs B' l'))
      subst B'
      exact congrArg (Sigma.mk B) (h.injective B he)
    · intro j
      obtain ⟨l,hl⟩ := h.covers j
      exact ⟨⟨key j,l⟩,hl⟩
  simpa [Fintype.card_sigma] using Fintype.card_congr (Equiv.ofBijective f hf)

-- Sketch: Sum each row's actual local charge in the vector fill.
-- The sum of the row widths is the original input length.
private theorem vectorFill_cost_sum {A : Type} (f : Fin K→Charged A) (es : List (Fin K)) (v : Vector A K) :
    (vectorFill f es v).cost=(es.map fun e=>(f e).cost+2).sum := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih => simp [vectorFill,ih,add_assoc]

theorem preparePlan_cost (key : Fin J→Fin K) : (preparePlan key).cost≤10*J+6*K := by
  have hw := width_sum (rows_valid key)
  simp only [preparePlan,Charged.thenDo_cost,Fibers.rowsPlan_cost,Fibers.rowsPlan_value,vectorPlan,
    Charged.pay_cost,Charged.pay_value,vectorFill_cost_sum,Buckets.sum_finRange,rowPlan,rowOfList_width]
  have he (B : Fin K) : (Buckets.row (Fibers.rows key) B).length=width (rowsOf key) B := (rows_width key B).symm
  simp only [he,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  rw [← Finset.mul_sum,hw,nsmul_eq_mul]
  simp only [Nat.cast_id]
  omega

end BlockFlow.Ipm.Nonlinear.CostTable
