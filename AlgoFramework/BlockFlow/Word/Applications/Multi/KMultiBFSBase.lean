import MachineKit.OwnedTabulateRegion
import MachineKit.VerifiedCountdown
import MachineKit.MovingRegion
import MachineKit.VerifiedRegionWork
import Engine.WordMetric
import Mathlib.Data.Finset.Card

/-!
# Lightweight `VerifiedRegion` primitives (`zerosRegion`, `bilinearEnv`, countdown cost helpers)

Decoupled leaf module with zero `BlockFlow` dependencies so downstream graph/spectral modules
(`FlatCSR`, `ExactMinCost.Helpers`, `KMultiBFS`) do not serialize behind `BlockFlow.Word.Program`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Applications.Multi

open Engine MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR

private theorem ownedTabulate_action_cost_local {X R : Type} [Inhabited R]
    (len : X → ℕ) (entry : X → ℕ → R)
    (keep : Algorithm (fun z : X × ℕ => (z, entry z.1 z.2)))
    (hkeep : ∀ z, keep.cost z = 1) (x : X) :
    (OwnedTabulate.plan entry keep len).cost x = 6 * len x + 4 := by
  rw [OwnedTabulate.plan_cost]
  unfold OwnedTabulate.traverseWork
  simp only [hkeep, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  omega

private def zeroNatEntry (_ : ℕ) (_ : ℕ) : ℕ := 0
private def zeroNatKeepFn (z : ℕ × ℕ) : (ℕ × ℕ) × ℕ := (z, 0)
private noncomputable def zeroNatKeepRegion :
    VerifiedRegion (fun z : ℕ × ℕ => (z, zeroNatEntry z.1 z.2)) :=
  (verified_action(zeroNatKeepFn)).congr (fun _ => rfl)
private noncomputable def zeroNatKeepTree :
    InvariantProgram zeroNatKeepRegion.plan.kernel := .infer _
private noncomputable def zeroNatKeepBound :
    OutputBound (fun z : ℕ × ℕ => (z, zeroNatEntry z.1 z.2)) :=
  Classical.choice
    (zeroNatKeepRegion.code.outputBound (ht := zeroNatKeepRegion.growth)
      zeroNatKeepRegion.plan.correct)
private noncomputable def zerosPlan :
    Algorithm (fun k : ℕ => (k, (List.range k).map (zeroNatEntry k))) :=
  OwnedTabulate.plan zeroNatEntry zeroNatKeepRegion.plan (fun k => k)
private instance : Growth zerosPlan.cost := by
  letI := zeroNatKeepRegion.growth
  change Growth (fun k : ℕ =>
    k + 1 + OwnedTabulate.traverseWork zeroNatEntry zeroNatKeepRegion.plan (fun k => k) k)
  unfold OwnedTabulate.traverseWork; infer_instance
private noncomputable def zerosTree : InvariantProgram zerosPlan.kernel :=
  OwnedTabulate.tree zeroNatEntry zeroNatKeepRegion.plan (fun k => k)
    zeroNatKeepRegion.code zeroNatKeepTree zeroNatKeepBound
private noncomputable def zerosTabRegion :
    VerifiedRegion (fun k : ℕ => (k, (List.range k).map (zeroNatEntry k))) :=
  VerifiedRegion.ofPlan zerosPlan (compile_invariant_region(zerosTree))

/-- Compiled `O(k + 1)` region returning `List.replicate k 0`. -/
noncomputable def zerosRegion : VerifiedRegion (fun k : ℕ => List.replicate k 0) :=
  (zerosTabRegion.thenDo (verified_action(fun z : ℕ × List ℕ => z.2))).congr (fun k => by
    change (List.range k).map (fun _ => (0 : ℕ)) = List.replicate k 0
    rw [List.map_const', List.length_range])

theorem zerosRegion_cost (k : ℕ) : zerosRegion.plan.cost k = 6 * k + 5 := by
  have hc : zerosTabRegion.plan.cost k = 6 * k + 4 :=
    ownedTabulate_action_cost_local (fun k : ℕ => k) zeroNatEntry zeroNatKeepRegion.plan
      (fun _ => rfl) k
  change zerosTabRegion.plan.cost k + 1 = 6 * k + 5
  omega

/-- Bilinear polynomial `Envelope` (`m * (i + 1) + m + i`) for accumulation countdowns. -/
def bilinearEnv : Envelope where
  eval m i := m * (i + 1) + m + i
  mono hm hi := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul hm (Nat.add_le_add_right hi 1)) hm) hi
  covers _ _ := by omega
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    exact Growth.add (f := fun x => f x * (g x + 1) + f x) (g := g)

/-- Helper: exact `Countdown.charge` when `flag = 0` and body has cost `1`. -/
theorem countdown_charge_const_one {A : Type} (step : A → A) (k : ℕ) (s : A) :
    Countdown.charge (fun _ => 0) step (fun _ => 1) k s = 3 * k + 1 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [Countdown.charge, if_true]
    rw [ih]
    omega

/-- Helper: `Countdown.charge` is always `≤ 3 * k + 1` when body has cost `1`. -/
theorem countdown_charge_le_const_one {A : Type} (flag : A → ℕ) (step : A → A) (k : ℕ) (s : A) :
    Countdown.charge flag step (fun _ => 1) k s ≤ 3 * k + 1 := by
  induction k generalizing s with
  | zero => simp [Countdown.charge]
  | succ k ih =>
    simp only [Countdown.charge]
    split_ifs
    · have := ih (step s); omega
    · omega

/-- Compressed-sparse-row adjacency specification for an endpoint map `endpoint : Fin m → Fin n`. -/
structure CSRSpec {n m : ℕ} (endpoint : Fin m → Fin n) (off adj : List ℕ) : Prop where
  off_len : off.length = n + 1
  adj_len : adj.length = m
  off_zero : off.getD 0 0 = 0
  off_last : off.getD n 0 = m
  off_mono : ∀ u : Fin n, off.getD u.val 0 ≤ off.getD (u.val + 1) 0
  off_deg : ∀ u : Fin n,
    off.getD (u.val + 1) 0 - off.getD u.val 0 =
      (Finset.univ.filter fun e : Fin m => endpoint e = u).card
  adj_lt : ∀ j < m, adj.getD j 0 < m
  adj_src : ∀ (u : Fin n) (j : ℕ),
    off.getD u.val 0 ≤ j → j < off.getD (u.val + 1) 0 →
      ∃ h : adj.getD j 0 < m, endpoint ⟨adj.getD j 0, h⟩ = u
  adj_surj : ∀ e : Fin m,
    ∃ j, off.getD (endpoint e).val 0 ≤ j ∧ j < off.getD ((endpoint e).val + 1) 0 ∧
      adj.getD j 0 = e.val

end BlockFlow.Word.Applications.Multi
