import BlockFlow.Impl.Finite.StageWords.Controller.Refine

/-! Actual physical point and split-envelope guards. Every
stored primal, signed price and split numerator is visited
once after materializing its public magnitude cap. -/
namespace BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
open Engine Engine.Library Engine.FixedGrid MachineKit.Control

namespace PointGuard
abbrev Input := PointWords × ℕ

def primalTick (B ok v : ℕ) : ℕ := if ok=1 ∧ v ≤ B then 1 else 0
def priceTick (B ok : ℕ) (v : Parts) : ℕ := if ok=1 ∧ magnitude v ≤ B then 1 else 0

def test (x : Input) := if pointFlag x.1 x.2 then (1:ℕ) else 0

def primalPass (x : Input) : ℕ := x.1.1.foldl (primalTick x.2) 1
def pricePass (x : Input) : ℕ := x.1.2.foldl (priceTick x.2) (primalPass x)

-- Sketch: The accumulating natural flag is one precisely when
-- all the visited entries and its incoming flag pass.
theorem fold_flag {A : Type} (p : A → Prop) [DecidablePred p] (xs : List A) (ok : ℕ) :
    xs.foldl (fun z v => if z=1 ∧ p v then (1:ℕ) else 0) ok=1 ↔
      ok=1 ∧ ∀ v∈xs,p v := by
  induction xs generalizing ok with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons,ih]
    by_cases hz : ok=1 <;> by_cases hp : p v <;> simp [hz,hp] <;> tauto

theorem fold_value {A : Type} (p : A → Prop) [DecidablePred p] (xs : List A) (ok : ℕ)
    (h : ok=0 ∨ ok=1) :
    xs.foldl (fun z v => if z=1 ∧ p v then (1:ℕ) else 0) ok=0 ∨
      xs.foldl (fun z v => if z=1 ∧ p v then (1:ℕ) else 0) ok=1 := by
  induction xs generalizing ok with
  | nil => exact h
  | cons v vs ih => rw [List.foldl_cons]; apply ih; split_ifs <;> simp

theorem pricePass_eq (x : Input) : pricePass x=test x := by
  have hp : primalPass x=0 ∨ primalPass x=1 := fold_value _ _ _ (Or.inr rfl)
  have hq : pricePass x=0 ∨ pricePass x=1 := fold_value _ _ _ hp
  have h : pricePass x=1 ↔ pointFlag x.1 x.2=true := by
    unfold pricePass priceTick primalPass primalTick
    rw [fold_flag,fold_flag]
    simp [pointFlag,List.all_eq_true]
  unfold test
  split_ifs with ht
  · exact h.mpr ht
  · exact hq.resolve_right (fun hh => ht (h.mp hh))

/-- Retained indexed scans preserve both original point arrays
without an extra copy of either one. -/
def primalEntry (x : Input) (ok i : ℕ) := primalTick x.2 ok (Coordinates.read x.1.1 i)
def priceEntry (x : Input) (ok i : ℕ) := priceTick x.2 ok (Coordinates.read x.1.2 i)

def primalScan : Algorithm (fun x : Input => (x,(List.range x.1.1.length).foldl (primalEntry x) 1)) :=
  (Algorithm.rangeCalls (fun x : Input => x.1.1.length) primalEntry (Algorithm.act
    (fun z : Input × ℕ × ℕ => primalEntry z.1 z.2.1 z.2.2))).prepare (fun x => (x,1))
def priceScan : Algorithm (fun z : Input × ℕ => (z.1,(List.range z.1.1.2.length).foldl (priceEntry z.1) z.2)) :=
  Algorithm.rangeCalls (fun x : Input => x.1.2.length) priceEntry (Algorithm.act
    (fun z : Input × ℕ × ℕ => priceEntry z.1 z.2.1 z.2.2))

-- Sketch: Map the actual consecutive indices into the stored
-- list, then use the original list fold along that enumeration.
theorem scan_eq {A B : Type} [Inhabited A] (f : B → A → B) (xs : List A) (z : B) :
    (List.range xs.length).foldl (fun acc i => f acc (Coordinates.read xs i)) z=xs.foldl f z := by
  rw [←List.foldl_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,Coordinates.read,List.getElem?_eq_getElem hj,Option.getD_some]

def plan : Algorithm (fun x : Input => (x,test x)) :=
  (primalScan.thenDo priceScan).congr (fun x => by
    change (x,(List.range x.1.2.length).foldl (priceEntry x)
      ((List.range x.1.1.length).foldl (primalEntry x) 1))=_
    unfold priceEntry primalEntry
    rw [scan_eq,scan_eq]
    exact congrArg (x,·) (pricePass_eq x))

end PointGuard

namespace SplitGuard
abbrev Input := List ℕ × (ℕ × ℕ × ℕ)
def tick (x : Input) (ok i : ℕ) : ℕ :=
  let u := Coordinates.read x.1 i
  if ok=1 ∧ x.2.1 ≤ x.2.2.1*u ∧ x.2.2.1*u ≤ x.2.1*(x.2.2.2+1) then 1 else 0

def test (x : Input) : ℕ := if 0 < x.2.1 then
  (List.range x.1.length).foldl (tick x) 1 else 0

def scanPlan : Algorithm (fun x : Input => (x,(List.range x.1.length).foldl (tick x) 1)) :=
  (Algorithm.rangeCalls (fun x : Input => x.1.length) tick (Algorithm.act
    (fun z : Input × ℕ × ℕ => tick z.1 z.2.1 z.2.2))).prepare (fun x => (x,1))
def plan : Algorithm (fun x : Input => (x,test x)) := scanPlan.map (fun z => (z.1,if 0 < z.1.2.1 then z.2 else 0))

-- Sketch: The indexed scan traverses precisely the stored
-- numerator list, preserving the common-scale inequalities.
theorem test_eq (x : Input) : test x=(if decide (0 < x.2.1) && x.1.all
    (fun u => decide (x.2.1 ≤ x.2.2.1*u ∧ x.2.2.1*u ≤ x.2.1*(x.2.2.2+1))) then 1 else 0) := by
  unfold test
  by_cases hS : 0 < x.2.1
  · rw [if_pos hS]
    simp only [hS,decide_true,Bool.true_and]
    unfold tick
    dsimp only
    rw [PointGuard.scan_eq (fun ok u => if ok=1 ∧ x.2.1 ≤ x.2.2.1*u ∧
      x.2.2.1*u ≤ x.2.1*(x.2.2.2+1) then (1:ℕ) else 0) x.1 1]
    have hv := PointGuard.fold_value
      (fun u => x.2.1 ≤ x.2.2.1*u ∧ x.2.2.1*u ≤ x.2.1*(x.2.2.2+1)) x.1 1 (Or.inr rfl)
    have he : x.1.foldl (fun ok u => if ok=1 ∧ x.2.1 ≤ x.2.2.1*u ∧
        x.2.2.1*u ≤ x.2.1*(x.2.2.2+1) then (1:ℕ) else 0) 1=1 ↔ _ :=
      PointGuard.fold_flag _ _ _
    simp only [true_and] at he
    split_ifs with ha
    · exact he.mpr (by simpa [List.all_eq_true] using ha)
    · exact hv.resolve_right (fun h => ha (by simpa [List.all_eq_true] using he.mp h))
  · simp [hS]

end SplitGuard
end BlockFlow.Impl.Finite.Outer.StageWords.Controller.Refine
