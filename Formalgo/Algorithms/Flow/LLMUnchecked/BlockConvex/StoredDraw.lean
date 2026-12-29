import Formalgo.Algorithms.Flow.LLMUnchecked.BlockConvex.StoredReplay
import BlockFlow.Gen.BinaryReplayCursor
import BlockFlow.Ipm.Nonlinear.Tape.BoolTape

set_option linter.all false

/-! # Independent Boolean requests and indexed tape replay

A Boolean tape can be requested as successive independent binary
digits. A linked adaptive caller uses the same request type, so
its entire random computation can be replayed from one flat tape. -/

namespace Formalgo.Algorithms.BlockConvexFlow.StoredTape
open BlockFlow BlockFlow.Gen Engine Engine.Independent
open BlockFlow.Ipm.Nonlinear

abbrev Ret := BinaryReplay.Ret

noncomputable def provide (_ : Unit) : PMF (Fin 2) :=
  PMF.uniformOfFintype (Fin 2)

def drawDigits : ℕ → Method Ret (List (Fin 2))
  | 0 => pure []
  | n+1 => do
    let b ← Method.ask ()
    List.cons b <$> drawDigits n

/-- Request exactly the prescribed number of Boolean tape cells. -/
def draw (n : ℕ) : Method Ret (List Bool) :=
  List.map finTwoEquiv <$> drawDigits n

theorem drawDigits_within (n : ℕ) : (drawDigits n).Within (fun _=>1) n := by
  induction n with
  | zero => exact Method.within_pure _ _
  | succ n ih =>
    simpa only [drawDigits,Nat.add_comm] using
      (Method.within_ask (R:=Ret) () (fun _=>1)).bind (fun b=>ih.map (List.cons b))

theorem draw_within (n : ℕ) : (draw n).Within (fun _=>1) n :=
  (drawDigits_within n).map _

-- Sketch: each request contributes one independent uniform digit.
-- Its continuation samples the remaining independent suffix.
theorem drawDigits_law (n : ℕ) :
    (drawDigits n).interpret provide = tapePMF (Law.uniform (Fin 2)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [drawDigits,Method.interpret_bind,Method.interpret_ask,tapePMF,← uniform_lawPMF]
    congr 1
    funext b
    rw [← bind_pure_comp,Method.interpret_bind,ih]
    rfl

theorem draw_law (n : ℕ) : (draw n).interpret provide = fairBits n := by
  unfold draw
  rw [← bind_pure_comp,Method.interpret_bind,drawDigits_law]
  change (tapePMF (Law.uniform (Fin 2)) n).map (List.map finTwoEquiv) = _
  exact Tape.uniform_tape_equiv finTwoEquiv n

/-- Replay the whole binary method from a Boolean tape, including
the consumed-prefix cursor. Short tapes use the usual zero padding. -/
def replay {A : Type} (m : Method Ret A) (bits : List Bool) : A × ℕ :=
  BinaryReplay.run (bits.map Bool.toNat) m 0

theorem replay_count {A : Type} (m : Method Ret A) (n : ℕ)
    (h : m.Within (fun _=>1) n) (bits : List Bool) :
    (replay m bits).2≤n := by
  simpa only [replay,zero_add] using (BinaryReplay.run_count (bits.map Bool.toNat) m 0 n h).2

-- Sketch: convert the fair Boolean list to the equidistributed
-- finite digit list. Indexed playback and ordinary playback agree,
-- so the finite binary-method interpretation gives exactly the law.
theorem replay_law {A : Type} {m : Method Ret A} {n : ℕ}
    (h : m.Within (fun _=>1) n) :
    (fairBits n).map (fun bits => (replay m bits).1) = m.interpret provide := by
  unfold fairBits provide
  rw [← BinaryReplay.law h]
  rw [← Tape.uniform_tape_equiv finTwoEquiv.symm n]
  rw [PMF.map_comp]
  congr 1
  funext bits
  change (BinaryReplay.run (bits.map Bool.toNat) m 0).1 =
    BinaryReplay.play m (bits.map finTwoEquiv.symm)
  rw [← BinaryReplay.run_bits]
  congr 2
  rw [List.map_map]
  exact List.map_congr_left (fun b _=>(Tape.boolWord_eq b).symm)

variable {I : BlockInstance} {f₀ : Fin I.m→ℝ} {L ε δ : ℝ}

/-- A stored solver query requests its complete fair tape, then runs
the numerical solver deterministically, returning the projected flow. -/
noncomputable def query (h : Valid I f₀ L ε δ) (a : ℕ) :
    Method Ret (Option (Fin I.m→ℝ)) :=
  (fun bits=>(run h a (oracle h a) bits).1.map Ipm.Driver.ExitResult.flow) <$>
    draw (bitBudget h a)

theorem query_within (h : Valid I f₀ L ε δ) (a : ℕ) :
    (query h a).Within (fun _=>1) (bitBudget h a) :=
  (draw_within _).map _

theorem query_law (h : Valid I f₀ L ε δ) (a : ℕ) :
    (query h a).interpret provide = flows h a (oracle h a) := by
  unfold query
  rw [← bind_pure_comp,Method.interpret_bind,draw_law]
  rfl

end Formalgo.Algorithms.BlockConvexFlow.StoredTape
