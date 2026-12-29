import BlockFlow.Word.BlockStep.Search
import BlockFlow.Word.BlockStep.Facts
import BlockFlow.Word.BlockStep.Correct.Link

/-! The rational values computed by one probe of the word program. -/

namespace BlockFlow.Word.BlockStep

open Engine BlockFlow.Spec BlockFlow.Gen
open Formalgo Formalgo.Lib.IR MachineKit.Control BlockFlow.Word.Eval
open BlockFlow.Rbcd.Ellipsoid.Solver
open BlockFlow.Ipm.Nonlinear
open BlockFlow.Ipm.Nonlinear.Execution.Regularizer
open Engine.RationalWords (encode decode)

set_option maxRecDepth 4096

theorem evalRat_bind_some {A B : Type} {p : Method (OpRet ℚ) A} {f : A → Method (OpRet ℚ) B}
    {a : A} {r : Option B} (h : evalRat p = some a) (hf : evalRat (f a) = r) :
    evalRat (p >>= f) = r := by
  rw [evalRat_bind, h]
  exact hf

/-- The moved point of a rational center. -/
def movedQ (x : Packet) (q : Fin x.size → ℚ) : Fin x.size → ℚ := fun j =>
  x.base j * (if 0 < 1 + x.h * q j then 1 + x.h * q j else 1)

theorem evalRat_moved (x : Packet) (q : Fin x.size → ℚ) :
    evalRat (Oracle.movedM 0 1 x.oracleData q) = some (movedQ x q) := by
  unfold Oracle.movedM
  refine evalRat_gather fun j => ?_
  unfold Oracle.movedCellM movedQ
  simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, Packet.oracleData]
  by_cases h : 0 < 1 + x.h * q j
  · have h' : ¬ 1 + x.h * q j ≤ 0 := not_le.2 h
    simp only [h', decide_false, Bool.false_eq_true, if_false, if_pos h]
    rfl
  · have h' : 1 + x.h * q j ≤ 0 := not_lt.1 h
    simp only [h', decide_true, if_true, if_neg h, evalRat_pure, mul_one]

theorem evalRat_guardScan {l : ℕ} (lo : ℚ) (y : Fin (l + 2) → ℚ) (js : List (Fin l)) :
    evalRat (guardScanM lo y js) =
      some (js.find? fun j => decide (y ⟨j.val + 2, by omega⟩ ≤ lo)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [guardScanM, evalRat_bind, evalRat_ask]
    simp only [replyRat, Option.bind_some]
    by_cases h : y ⟨j.val + 2, by omega⟩ ≤ lo
    · rw [List.find?_cons_of_pos (by simpa using h)]
      simp only [h, decide_true, if_true, evalRat_pure]
    · rw [List.find?_cons_of_neg (by simpa using h)]
      simp only [h, decide_false, Bool.false_eq_true, if_false]
      exact ih

/-- The cut `-e_j`, at the padded position of member `j`. -/
def cutQ (l : ℕ) (j : Fin l) : Fin (l + 2) → ℚ := fun a => if a.val = j.val + 2 then -1 else 0

theorem evalRat_domain {l : ℕ} (lo : ℚ) (y : Fin (l + 2) → ℚ) :
    evalRat (domainL lo y) = some
      (((List.finRange l).find? fun j => decide (y ⟨j.val + 2, by omega⟩ ≤ lo)).map (cutQ l)) := by
  unfold domainL
  rw [evalRat_bind, evalRat_guardScan]
  simp only [Option.bind_some]
  cases (List.finRange l).find? fun j => decide (y ⟨j.val + 2, by omega⟩ ≤ lo) with
  | none => rfl
  | some j =>
    simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, evalRat_pure,
      Option.map_some]
    rfl

/-- The block map at `ℚ` with the cost reply `g`. -/
def blockQ {l : ℕ} (d : Oracle.Data ℚ l) (g r : Fin l → ℚ) : Fin l → ℚ := fun j =>
  let z := d.base j * (if 0 < 1 + d.h * r j then 1 + d.h * r j else 1)
  d.base j / (d.alpha * d.h) *
    (d.tau * (if d.loads then g j else 0) + d.linear j - d.mult j / z - d.price j)

theorem evalRat_blockM {l : ℕ} (d : Oracle.Data ℚ l) (g r : Fin l → ℚ) :
    evalRat (Oracle.blockM d (fun _ => pure g) r) = some (blockQ d g r) := by
  have hm : evalRat (Oracle.movedM 0 1 d r) =
      some (fun j => d.base j * (if 0 < 1 + d.h * r j then 1 + d.h * r j else 1)) := by
    unfold Oracle.movedM
    refine evalRat_gather fun j => ?_
    unfold Oracle.movedCellM
    simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some]
    by_cases h : 0 < 1 + d.h * r j
    · have h' : ¬ 1 + d.h * r j ≤ 0 := not_le.2 h
      simp only [h', decide_false, Bool.false_eq_true, if_false, if_pos h]
      rfl
    · have h' : 1 + d.h * r j ≤ 0 := not_lt.1 h
      simp only [h', decide_true, if_true, if_neg h, evalRat_pure, mul_one]
  have hg : evalRat (if d.loads then (pure g : Method (OpRet ℚ) (Fin l → ℚ))
      else pure fun _ => 0) = some (fun j => if d.loads then g j else 0) := by
    cases d.loads <;> rfl
  unfold Oracle.blockM
  simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some, hm, hg]
  unfold Oracle.residualM
  refine evalRat_gather fun j => ?_
  unfold Oracle.residualCellM blockQ
  simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some]
  exact evalRat_ask _

/-- The exact scaled residual formed by `gradientL`. -/
def resQ {l : ℕ} (σ rate : ℚ) (hv : Fin (l + 2) → ℚ) (bl rhs : Fin l → ℚ) : Fin (l + 2) → ℚ :=
  fun a => if ha : 2 ≤ a.val then
    σ * hv a + (bl ⟨a.val - 2, by have := a.isLt; omega⟩ / rate -
      rhs ⟨a.val - 2, by have := a.isLt; omega⟩)
  else σ * hv a

theorem evalRat_gradient {l : ℕ} (f : ℕ) (σ rate : ℚ) (d : Oracle.Data ℚ l)
    (g rhs : Fin l → ℚ) (y hv : Fin (l + 2) → ℚ) (hh : ∀ a, evalRat (hM (y a) f) = some (hv a)) :
    evalRat (gradientL f σ d (fun _ => pure g) rate rhs y) =
      some (resQ σ rate hv (blockQ d g fun j => y ⟨j.val + 2, by omega⟩) rhs) := by
  unfold gradientL
  rw [evalRat_bind, evalRat_blockM]
  simp only [Option.bind_some]
  refine evalRat_gather fun a => ?_
  rw [evalRat_bind, hh a]
  simp only [Option.bind_some, evalRat_bind, evalRat_ask, replyRat, resQ]
  by_cases ha : 2 ≤ a.val
  · rw [dif_pos ha, dif_pos ha]
    simp only [evalRat_bind, evalRat_ask, replyRat, Option.bind_some]
    exact evalRat_ask _
  · rw [dif_neg ha, dif_neg ha]
    rfl

/-- The answer of the residual visit, given the exact scaled residual `e`. -/
def decideQ {n : ℕ} (P : ℕ) (σ om : ℚ) (e : Fin n → ℚ) : Option (Fin n → ℚ) :=
  if σ ≠ 0 ∧ ∑ a, gridQ P (e a) * gridQ P (e a) ≤ (σ * (om / 2)) ^ 2 then none
  else some fun a => gridQ P (e a)

theorem evalRat_residualProbe {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (s : S) (x : Packet) (y hv : Fin (x.size + 2) → ℚ)
    (hh : ∀ a, evalRat (hM (y a) x.fuelH) = some (hv a)) :
    let z := movedQ x fun j => y ⟨j.val + 2, by omega⟩
    let reply := scaledReply E s x z
    let σ := blockScale x.M reply.1
    evalRat (residualProbe E s x y) = some (decideQ x.P σ x.omega
      (resQ σ x.rate hv (blockQ (scaleData σ x.oracleData) reply.2
        fun j => y ⟨j.val + 2, by omega⟩) fun j => σ * x.rhs j)) := by
  intro z reply σ
  unfold residualProbe
  refine evalRat_bind_some (evalRat_moved _ _) ?_
  refine evalRat_bind_some (evalRat_gradient _ _ _ _ _ _ _ _ hh) ?_
  refine evalRat_bind_some (evalRat_dot _ _) ?_
  refine evalRat_bind_some (evalRat_ask _) ?_
  simp only [evalRat_pure, decide_eq_true_eq]
  rfl

theorem evalRat_probe {S : Type} [Layout S] [Formalgo.Code S ℕ] (E : Evaluator S)
    (s : S) (x : Packet) (y : Fin (x.size + 2) → ℚ) :
    evalRat (probeQ E s x y) =
      if ∑ a, y a * y a ≤ x.R ^ 2 then
        match (List.finRange x.size).find? fun j =>
            decide (y ⟨j.val + 2, by omega⟩ ≤ -1 / x.h + x.rho) with
        | some j => some (some (cutQ x.size j))
        | none => evalRat (residualProbe E s x y)
      else some (some y) := by
  unfold probeQ
  refine evalRat_bind_some (evalRat_dot _ _) ?_
  refine evalRat_bind_some (evalRat_ask _) ?_
  by_cases h : ∑ a, y a * y a ≤ x.R ^ 2
  · rw [if_pos h]
    simp only [h, decide_true, if_true]
    refine evalRat_bind_some (evalRat_domain _ _) ?_
    cases (List.finRange x.size).find? fun j =>
      decide (y ⟨j.val + 2, by omega⟩ ≤ -1 / x.h + x.rho) <;> rfl
  · rw [if_neg h]
    simp only [h, decide_false, Bool.false_eq_true, if_false, evalRat_pure]

end BlockFlow.Word.BlockStep
