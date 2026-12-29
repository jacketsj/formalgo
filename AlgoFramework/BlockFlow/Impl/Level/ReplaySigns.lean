import BlockFlow.Impl.Level.Replay
import Engine.Coordinates

/-! # Indexed replay of the complete sign reservation

A table draws in increasing vertex order and successive rows
use consecutive, nonoverlapping intervals. The decoder takes
the low bit, reading zero when the supplied list is exhausted.
-/

namespace BlockFlow.Impl.Level.Replay
open Engine BlockFlow.MaxFlow.Input BlockFlow.Gen

def row (xs : List ℕ) (i n : ℕ) (v : Fin n) :=
  decide (Coordinates.read xs (i+v.val) % 2 ≠ 0)

def tape (xs : List ℕ) (i n T : ℕ) :=
  (List.range T).map fun j => row xs (i+j*n) n

theorem digit_eq (xs : List ℕ) (i : ℕ) :
    BinaryReplay.run xs (finTwoEquiv <$> drawDigit) i =
      (decide (Coordinates.read xs i % 2 ≠ 0),i+1) := by
  rw [BinaryReplay.run_map]
  change (finTwoEquiv (BinaryReplay.read xs i),i+1) = _
  suffices ∀ v : Fin 2, finTwoEquiv v = decide (v.val ≠ 0) from
    Prod.ext (this (BinaryReplay.read xs i)) rfl
  decide

theorem run_row (xs : List ℕ) (i n : ℕ) :
    BinaryReplay.run xs (Coin.table (finTwoEquiv <$> drawDigit) n) i =
      (row xs i n,i+n) := by
  induction n with
  | zero =>
    apply Prod.ext
    · exact funext fun v => Fin.elim0 v
    · rfl
  | succ n ih =>
    rw [Coin.table_succ,Coin.pair,BinaryReplay.run_bind,ih,
      BinaryReplay.run_bind,digit_eq]
    apply Prod.ext
    · change Fin.snoc (α := fun _ => Bool) (row xs i n)
        (decide (Coordinates.read xs (i+n) % 2 ≠ 0)) = _
      funext v
      cases v using Fin.lastCases <;> simp [row]
    · rfl

theorem tape_succ (xs : List ℕ) (i n T : ℕ) :
    tape xs i n (T+1) = row xs i n :: tape xs (i+n) n T := by
  unfold tape
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  simp only [Nat.zero_mul,Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply,Nat.succ_mul]
  rw [show i+(j*n+n) = i+n+j*n by omega]

theorem run_tape (xs : List ℕ) (i n T : ℕ) :
    BinaryReplay.run xs (signTape drawDigit n T) i =
      (tape xs i n T,i+n*T) := by
  unfold signTape
  induction T generalizing i with
  | zero => simp [repeatDraw,tape]; rfl
  | succ T ih =>
    rw [repeatDraw,BinaryReplay.run_bind,run_row,BinaryReplay.run_bind,ih,tape_succ]
    exact Prod.ext rfl (show i+n+n*T = i+n*(T+1) by rw [Nat.mul_succ]; omega)

theorem signs (xs : List ℕ) (i n T : ℕ) :
    run xs (Method.ask (R := Ret ℚ) (.signs n T)) i = (some (tape xs i n T),i+n*T) := by
  have h : digits (rationalSigns (Method.ask (R := Ret ℚ) (.signs n T))) =
      some <$> signTape drawDigit n T := by
    change digits (some <$> Method.ask (R := SignRet) ⟨n,T⟩) = _
    rw [digits_map]
    let inj : Method.Reduction SignRet FiniteRandomRet :=
      fun q => Method.ask (R := FiniteRandomRet) (.inl q)
    have hh : digits (Method.ask (R := SignRet) ⟨n,T⟩) = signTape drawDigit n T :=
      (congrArg (Method.link drawRandom) (Method.link_ask (R := SignRet) (T := FiniteRandomRet) (⟨n,T⟩ : SignQuery) inj)).trans
        (Method.link_ask (R := FiniteRandomRet) (.inl ⟨n,T⟩) drawRandom)
    rw [hh]
  rw [run,h]
  exact (BinaryReplay.run_map xs (signTape drawDigit n T) some i).trans (by
    rw [run_tape])

end BlockFlow.Impl.Level.Replay
