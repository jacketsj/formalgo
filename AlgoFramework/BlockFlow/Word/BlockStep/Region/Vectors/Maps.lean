import Engine.Library.PublicPowerRegion
import Engine.RationalReductionWord
import MachineKit.OwnedTabulateRegion
import MachineKit.VerifiedRegionWork
import Mathlib.Tactic

/-! List maps of the three scalar loops used by the vector kernels: rational
reduction, ceiling logarithm and capped dyadic powers. -/

namespace BlockFlow.Word.BlockStep.Region.Vectors

open Engine Engine.Library MachineKit.Control
open Formalgo Formalgo.Lib.IR

private theorem range_map {A B : Type} [Inhabited A] (xs : List A) (f : A → B) :
    (List.range xs.length).map (fun i => f (xs.getD i default)) = xs.map f := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]

private theorem sum_le_const {A : Type} (xs : List A) (f : A → ℕ) (C : ℕ)
    (h : ∀ a ∈ xs, f a ≤ C) : (xs.map f).sum ≤ xs.length * C := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

/-! ## Rational reduction -/

noncomputable def reduceRegion : VerifiedRegion RationalWords.reduce :=
  VerifiedRegion.ofBound RationalWords.reducePlan RationalWords.reduceCode
    RationalWords.reduceWork RationalWords.reducePlan_cost

abbrev RedJob := ℕ × List RationalWords.Words
abbrev RedAt := RedJob × ℕ

def redEntry (x : RedJob) (i : ℕ) : RationalWords.Words :=
  RationalWords.reduce (x.2.getD i default)

def redPrepare (x : RedAt) := (x.1.2.getD x.2 default, x)

noncomputable def redKeep : VerifiedRegion (fun x : RedAt => (x, redEntry x.1 x.2)) :=
  (((verified_action(redPrepare)).thenDo (reduceRegion.first RedAt)).thenDo
    (verified_action(fun z : RationalWords.Words × RedAt => (z.2, z.1)))).congr (fun _ => rfl)

noncomputable def redKeepTree : InvariantProgram redKeep.plan.kernel :=
  .thenDo (.thenDo (.infer _)
    (InvariantProgram.retain RationalWords.reduceCode RationalWords.reduceTree RedAt)) (.infer _)

noncomputable def redBound : OutputBound (fun x : RedAt => (x, redEntry x.1 x.2)) :=
  Classical.choice (redKeep.code.outputBound (ht := redKeep.growth) redKeep.plan.correct)

def redList (x : RedJob) := (List.range x.1).map (redEntry x)

noncomputable def redListPlan : Algorithm redList :=
  (OwnedTabulate.plan redEntry redKeep.plan Prod.fst).map Prod.snd

instance : Growth redListPlan.cost := by
  letI := redKeep.growth
  change Growth (fun x : RedJob => x.1 + 1 +
    OwnedTabulate.traverseWork redEntry redKeep.plan Prod.fst x + 1)
  unfold OwnedTabulate.traverseWork
  infer_instance

noncomputable def redListTree : InvariantProgram redListPlan.kernel :=
  .thenDo (OwnedTabulate.tree redEntry redKeep.plan Prod.fst redKeep.code redKeepTree redBound)
    (.infer _)

noncomputable def redListCode := compile_invariant_region(redListTree)

noncomputable def redListRegion : VerifiedRegion redList :=
  VerifiedRegion.ofPlan redListPlan redListCode

noncomputable def mapReduce :
    VerifiedRegion (fun xs : List RationalWords.Words => xs.map RationalWords.reduce) :=
  ((verified_action(fun xs : List RationalWords.Words => (xs.length, xs))).thenDo
    redListRegion).congr (fun xs => range_map xs RationalWords.reduce)

theorem mapReduce_cost (xs : List RationalWords.Words) (C : ℕ)
    (h : ∀ a ∈ xs, RationalWords.reduceWork a ≤ C) :
    mapReduce.plan.cost xs ≤ xs.length * (C + 12) + 10 := by
  have hk : ∀ x : RedAt, redKeep.plan.cost x =
      RationalWords.reduceWork (x.1.2.getD x.2 default) + 2 := by
    intro x
    simp only [redKeep, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost, reduceRegion,
      VerifiedRegion.ofBound_cost, redPrepare]
    omega
  change 1 + ((OwnedTabulate.plan redEntry redKeep.plan Prod.fst).cost (xs.length, xs) + 1) ≤ _
  rw [OwnedTabulate.plan_cost]
  unfold OwnedTabulate.traverseWork
  simp_rw [hk]
  change 1 + (xs.length + 1 + (((List.range xs.length).map
    (fun i => RationalWords.reduceWork (xs.getD i default) + 2 + 4)).sum + 3) + 1) ≤ _
  rw [range_map xs (fun a => RationalWords.reduceWork a + 2 + 4)]
  have := sum_le_const xs (fun a => RationalWords.reduceWork a + 2 + 4) (C + 6)
    (fun a ha => by have := h a ha; omega)
  have e1 : xs.length * (C + 12) = xs.length * (C + 6) + xs.length * 6 := by ring
  omega

/-! ## Ceiling logarithm -/

abbrev LogJob := ℕ × List ℕ
abbrev LogAt := LogJob × ℕ

def logEntry (x : LogJob) (i : ℕ) : ℕ := Nat.clog 2 (x.2.getD i default)

def logPrepare (x : LogAt) := (x.1.2.getD x.2 default, x)

noncomputable def logKeep : VerifiedRegion (fun x : LogAt => (x, logEntry x.1 x.2)) :=
  (((verified_action(logPrepare)).thenDo (ceilLogRegion.first LogAt)).thenDo
    (verified_action(fun z : ℕ × LogAt => (z.2, z.1)))).congr (fun _ => rfl)

noncomputable def logKeepTree : InvariantProgram logKeep.plan.kernel :=
  .thenDo (.thenDo (.infer _)
    (InvariantProgram.retain ceilLogCode ceilLogTree LogAt)) (.infer _)

noncomputable def logBound : OutputBound (fun x : LogAt => (x, logEntry x.1 x.2)) :=
  Classical.choice (logKeep.code.outputBound (ht := logKeep.growth) logKeep.plan.correct)

def logList (x : LogJob) := (List.range x.1).map (logEntry x)

noncomputable def logListPlan : Algorithm logList :=
  (OwnedTabulate.plan logEntry logKeep.plan Prod.fst).map Prod.snd

instance : Growth logListPlan.cost := by
  letI := logKeep.growth
  change Growth (fun x : LogJob => x.1 + 1 +
    OwnedTabulate.traverseWork logEntry logKeep.plan Prod.fst x + 1)
  unfold OwnedTabulate.traverseWork
  infer_instance

noncomputable def logListTree : InvariantProgram logListPlan.kernel :=
  .thenDo (OwnedTabulate.tree logEntry logKeep.plan Prod.fst logKeep.code logKeepTree logBound)
    (.infer _)

noncomputable def logListCode := compile_invariant_region(logListTree)

noncomputable def logListRegion : VerifiedRegion logList :=
  VerifiedRegion.ofPlan logListPlan logListCode

noncomputable def mapCLog : VerifiedRegion (fun xs : List ℕ => xs.map (Nat.clog 2)) :=
  ((verified_action(fun xs : List ℕ => (xs.length, xs))).thenDo
    logListRegion).congr (fun xs => range_map xs (Nat.clog 2))

theorem mapCLog_cost (xs : List ℕ) (C : ℕ) (h : ∀ a ∈ xs, ceilLogWork a ≤ C) :
    mapCLog.plan.cost xs ≤ xs.length * (C + 12) + 10 := by
  have hk : ∀ x : LogAt, logKeep.plan.cost x =
      ceilLogWork (x.1.2.getD x.2 default) + 2 := by
    intro x
    simp only [logKeep, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost, ceilLogRegion,
      VerifiedRegion.ofBound_cost, logPrepare]
    omega
  change 1 + ((OwnedTabulate.plan logEntry logKeep.plan Prod.fst).cost (xs.length, xs) + 1) ≤ _
  rw [OwnedTabulate.plan_cost]
  unfold OwnedTabulate.traverseWork
  simp_rw [hk]
  change 1 + (xs.length + 1 + (((List.range xs.length).map
    (fun i => ceilLogWork (xs.getD i default) + 2 + 4)).sum + 3) + 1) ≤ _
  rw [range_map xs (fun a => ceilLogWork a + 2 + 4)]
  have := sum_le_const xs (fun a => ceilLogWork a + 2 + 4) (C + 6)
    (fun a ha => by have := h a ha; omega)
  have e1 : xs.length * (C + 12) = xs.length * (C + 6) + xs.length * 6 := by ring
  omega

/-! ## Capped dyadic powers -/

abbrev PowJob := ℕ × List (ℕ × ℕ)
abbrev PowAt := PowJob × ℕ

def powOne (p : ℕ × ℕ) : ℕ := cappedPower p.1 p.2

def powEntry (x : PowJob) (i : ℕ) : ℕ := powOne (x.2.getD i default)

def powPrepare (x : PowAt) := (x.1.2.getD x.2 default, x)

noncomputable def powKeep : VerifiedRegion (fun x : PowAt => (x, powEntry x.1 x.2)) :=
  (((verified_action(powPrepare)).thenDo (cappedDyadicRegion.first PowAt)).thenDo
    (verified_action(fun z : ℕ × PowAt => (z.2, z.1)))).congr (fun _ => rfl)

noncomputable def powKeepTree : InvariantProgram powKeep.plan.kernel :=
  .thenDo (.thenDo (.infer _)
    (InvariantProgram.retain cappedDyadicCode cappedDyadicTree PowAt)) (.infer _)

noncomputable def powBound : OutputBound (fun x : PowAt => (x, powEntry x.1 x.2)) :=
  Classical.choice (powKeep.code.outputBound (ht := powKeep.growth) powKeep.plan.correct)

def powList (x : PowJob) := (List.range x.1).map (powEntry x)

noncomputable def powListPlan : Algorithm powList :=
  (OwnedTabulate.plan powEntry powKeep.plan Prod.fst).map Prod.snd

instance : Growth powListPlan.cost := by
  letI := powKeep.growth
  change Growth (fun x : PowJob => x.1 + 1 +
    OwnedTabulate.traverseWork powEntry powKeep.plan Prod.fst x + 1)
  unfold OwnedTabulate.traverseWork
  infer_instance

noncomputable def powListTree : InvariantProgram powListPlan.kernel :=
  .thenDo (OwnedTabulate.tree powEntry powKeep.plan Prod.fst powKeep.code powKeepTree powBound)
    (.infer _)

noncomputable def powListCode := compile_invariant_region(powListTree)

noncomputable def powListRegion : VerifiedRegion powList :=
  VerifiedRegion.ofPlan powListPlan powListCode

noncomputable def mapPow : VerifiedRegion (fun xs : List (ℕ × ℕ) => xs.map powOne) :=
  ((verified_action(fun xs : List (ℕ × ℕ) => (xs.length, xs))).thenDo
    powListRegion).congr (fun xs => range_map xs powOne)

theorem mapPow_cost (xs : List (ℕ × ℕ)) (C : ℕ) (h : ∀ a ∈ xs, cappedDyadicWork a ≤ C) :
    mapPow.plan.cost xs ≤ xs.length * (C + 12) + 10 := by
  have hk : ∀ x : PowAt, powKeep.plan.cost x =
      cappedDyadicWork (x.1.2.getD x.2 default) + 2 := by
    intro x
    simp only [powKeep, VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
      VerifiedRegion.first_cost, VerifiedRegion.action_cost, cappedDyadicRegion,
      VerifiedRegion.ofBound_cost, powPrepare]
    omega
  change 1 + ((OwnedTabulate.plan powEntry powKeep.plan Prod.fst).cost (xs.length, xs) + 1) ≤ _
  rw [OwnedTabulate.plan_cost]
  unfold OwnedTabulate.traverseWork
  simp_rw [hk]
  change 1 + (xs.length + 1 + (((List.range xs.length).map
    (fun i => cappedDyadicWork (xs.getD i default) + 2 + 4)).sum + 3) + 1) ≤ _
  rw [range_map xs (fun a => cappedDyadicWork a + 2 + 4)]
  have := sum_le_const xs (fun a => cappedDyadicWork a + 2 + 4) (C + 6)
    (fun a ha => by have := h a ha; omega)
  have e1 : xs.length * (C + 12) = xs.length * (C + 6) + xs.length * 6 := by ring
  omega

end BlockFlow.Word.BlockStep.Region.Vectors
