import Formalgo.Lib.IR.Compile
import Formalgo.Lib.IR.Sugar
import Mathlib.Data.Nat.Size

namespace Arithmetic

open Formalgo Formalgo.Lib.IR

private def body : Stmt :=
  (2 ←ₑ V 0 - (V 0 / V 1) * V 1) ;;
  (0 ←ₑ V 1) ;;
  (1 ←ₑ V 2)

private def loop : Stmt := .whileLoop (V 1 ≠ₑ 0) body

def prog : Prog where
  mainLocals := 3
  main := .readIn 0 ;; .readIn 1 ;; loop ;; .writeOut (V 0)

def spec : IOSpec (ℕ × ℕ) ℕ := ⟨fun x y => y = x.1.gcd x.2⟩

private theorem prog_wf : prog.wf := by
  simp only [prog, loop, body, Prog.wf, Stmt.wfCalls, Stmt.maxVar, Expr.maxVar, V,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true]
  decide

private def turns (a b : ℕ) : ℕ :=
  if hb : b = 0 then 0 else 1 + turns b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hb)

private theorem twice_mod_lt {b r : ℕ} (hr : 0 < r) (hlt : r < b) :
    2 * (b % r) < b := by
  by_cases h : 2 * r ≤ b
  · have := Nat.mod_lt b hr
    omega
  · have := Nat.mod_le (b - r) r
    rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hlt)]
    omega

private theorem turns_bound (k : ℕ) (a b : ℕ) (h : b < 2 ^ k) :
    turns a b ≤ 2 * k := by
  induction k generalizing a b with
  | zero =>
    have hb : b = 0 := by simpa using h
    simp [turns, hb]
  | succ k ih =>
    by_cases hb : b = 0
    · simp [turns, hb]
    · rw [turns, dif_neg hb]
      by_cases hr : a % b = 0
      · simp [hr, turns]; omega
      · rw [turns, dif_neg hr]
        have hlt := twice_mod_lt (Nat.pos_of_ne_zero hr) (Nat.mod_lt a (Nat.pos_of_ne_zero hb))
        have hpow : b % (a % b) < 2 ^ k := by
          rw [pow_succ] at h
          omega
        have := ih (a % b) (b % (a % b)) hpow
        omega

private theorem loop_exec (a b W : ℕ) (s : State)
    (ha : s.env 0 = a) (hb : s.env 1 = b)
    (haW : a < W) (hbW : b < W) (hW : 1 < W) :
    ∃ f, Exec [] W loop s f (4 * turns a b + 1) ∧
      f.inStream = s.inStream ∧ f.outStream = s.outStream ∧ f.env 0 = a.gcd b := by
  have hzero : 0 < W := by omega
  by_cases bz : b = 0
  · subst b
    refine ⟨s, ?_, rfl, rfl, by simpa [bz] using ha⟩
    rw [turns, dif_pos bz]
    apply Exec.whileFalse
    simp [evalExpr, evalBinOp, bz, hzero, hW]
  · have hrem : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero bz)
    have hremW := hrem.trans hbW
    have splitTotal := Nat.mod_add_div a b
    rw [Nat.mul_comm b] at splitTotal
    have hmul : a / b * b ≤ a := by omega
    have hmulW := lt_of_le_of_lt hmul haW
    have hsub : a - a / b * b = a % b := by omega
    let s₁ := { s with env := s.env.set 2 (a % b) }
    let s₂ := { s₁ with env := s₁.env.set 0 b }
    let s₃ := { s₂ with env := s₂.env.set 1 (a % b) }
    have step₁ : Exec [] W (2 ←ₑ V 0 - (V 0 / V 1) * V 1) s s₁ 1 := by
      apply Exec.setVar
      change evalExpr W s.env (.bin .sub (.var 0) (.bin .mul (.bin .div (.var 0) (.var 1)) (.var 1))) = _
      simp [evalExpr, evalBinOp, ha, hb, haW, hbW, hmul, hmulW, hsub]
    have step₂ : Exec [] W (0 ←ₑ V 1) s₁ s₂ 1 := by
      apply Exec.setVar
      simp [s₁, evalExpr, Env.set, hb, hbW]
    have step₃ : Exec [] W (1 ←ₑ V 2) s₂ s₃ 1 := by
      apply Exec.setVar
      simp [s₂, s₁, evalExpr, Env.set, hremW]
    obtain ⟨f, hf, hi, ho, hg⟩ := loop_exec b (a % b) W s₃
      (by simp [s₃, s₂, Env.set]) (by simp [s₃, Env.set]) hbW hremW hW
    have hrec : a.gcd b = b.gcd (a % b) := by
      calc
        a.gcd b = b.gcd a := Nat.gcd_comm _ _
        _ = (a % b).gcd b := Nat.gcd_rec _ _
        _ = b.gcd (a % b) := Nat.gcd_comm _ _
    refine ⟨f, ?_, hi, ho, hg.trans hrec.symm⟩
    rw [turns, dif_neg bz, show 4 * (1 + turns b (a % b)) + 1 =
      1 + 3 + (4 * turns b (a % b) + 1) by omega]
    refine Exec.whileTrue (v := 1) ?_ (by decide)
      (Exec.seq step₁ (Exec.seq step₂ step₃)) hf
    simp [evalExpr, evalBinOp, hb, hbW, hW, hzero, bz]
termination_by b
decreasing_by exact hrem

def valueBound (x : ℕ × ℕ) := max x.1 x.2 + 2

def stepBound (x : ℕ × ℕ) := 8 * (max x.1 x.2).size + 4

private theorem encode_pair (x : ℕ × ℕ) :
    Code.encode (Value := ℕ) x = [x.1, x.2] := rfl

private theorem realizes : AlgoIR.Realizes prog spec valueBound stepBound := by
  intro x
  let W := valueBound x
  have hW : 1 < W := by simp [W, valueBound]
  have hm : max x.1 x.2 < W := by unfold W valueBound; omega
  have ha : x.1 < W := (Nat.le_max_left _ _).trans_lt hm
  have hb : x.2 < W := (Nat.le_max_right _ _).trans_lt hm
  let s : State := ⟨Env.empty, [], [x.1, x.2], []⟩
  let s₁ := { s with env := s.env.set 0 x.1, inStream := [x.2] }
  let s₂ := { s₁ with env := s₁.env.set 1 x.2, inStream := [] }
  have r₁ : Exec [] W (.readIn 0) s s₁ 1 := Exec.readIn s rfl ha
  have r₂ : Exec [] W (.readIn 1) s₁ s₂ 1 := Exec.readIn s₁ rfl hb
  obtain ⟨f, hf, hi, ho, hg⟩ := loop_exec x.1 x.2 W s₂
    (by simp [s₂, s₁, Env.set]) (by simp [s₂, Env.set]) ha hb hW
  let result := x.1.gcd x.2
  have hresult : result < W := by
    by_cases hz : x.1 = 0
    · simpa [result, hz] using hb
    · exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hz)).trans_lt ha
  let out := { f with outStream := f.outStream ++ [result] }
  have write : Exec [] W (.writeOut (V 0)) f out 1 := by
    apply Exec.writeOut
    simp [evalExpr, hg, hresult, result] at *
  refine ⟨result, out, 1 + (1 + ((4 * turns x.1 x.2 + 1) + 1)), ?_, ?_, hi, ?_, rfl⟩
  · rw [encode_pair]
    exact Exec.seq r₁ (Exec.seq r₂ (Exec.seq hf write))
  · have hpow := (Nat.le_max_right x.1 x.2).trans_lt (Nat.lt_size_self _)
    have hturn := turns_bound (max x.1 x.2).size x.1 x.2 hpow
    unfold stepBound
    omega
  · simp [out, ho, s₂, s₁, s, Code.encode]

private theorem polynomial :
    ∃ C d, ∀ x, valueBound x + stepBound x ≤ C * (inputMetric x + 2) ^ d := by
  refine ⟨10, 1, fun x => ?_⟩
  have hmax : max x.1 x.2 ≤ inputMetric x := by
    apply max_le
    · exact le_inputMetric x (by simp [encode_pair])
    · exact le_inputMetric x (by simp [encode_pair])
  have hsize : (max x.1 x.2).size ≤ max x.1 x.2 :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [valueBound, stepBound, pow_one]
  omega

/-- Euclid's algorithm takes logarithmically many arithmetic word-RAM steps. -/
theorem gcd_solvableWithin :
    ∃ C, (tdWordRAM [.less, .add, .sub, .mul, .div]).SolvableWithin spec
      (fun x => C * ((max x.1 x.2).size + 1)) := by
  let ops : List WordRAM.Operation := [.less, .add, .sub, .mul, .div]
  have hsup := compileNat_supported (compileBlock prog) ops
    (by simp [ops]) (by simp [ops]) (by simp [ops]) (.inr (by simp [ops]))
  obtain ⟨C, hc⟩ := AlgoIR.solvableWithin_of_supported ops prog hsup prog_wf spec
    valueBound stepBound (fun x => by simp [valueBound]) polynomial realizes
    (fun x => 8 * ((max x.1 x.2).size + 1)) (fun x => by unfold stepBound; omega)
  exact ⟨C * 8, by simpa only [Nat.mul_assoc] using hc⟩

end Arithmetic
