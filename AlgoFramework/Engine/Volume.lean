import Engine.Deploy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Engine.Routing

variable {K V E Q : Type}

@[simp] theorem track_seeds_length (r : Routing K V E) (start : Q) (update : Q → E → Q) :
    (r.track start update).seeds.length = r.seeds.length :=
  List.length_map _

theorem track_rules_length (r : Routing K V E) (start : Q) (update : Q → E → Q)
    (kq : K × Q) : ((r.track start update).rules kq).length = (r.rules kq.1).length :=
  List.length_map _

@[simp] theorem track_rule_sum [Fintype K] [Fintype Q] (r : Routing K V E) (start : Q) (update : Q → E → Q) :
    (∑ kq, ((r.track start update).rules kq).length) =
      Fintype.card Q * ∑ k, (r.rules k).length := by
  simp only [track_rules_length, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, Finset.mul_sum]

@[simp] theorem track_volume [Fintype K] [Fintype Q] (r : Routing K V E) (start : Q) (update : Q → E → Q) :
    (r.track start update).volume =
      r.seeds.length + Fintype.card Q * (∑ k, (r.rules k).length) := by
  simp only [volume, track_seeds_length, track_rule_sum]

structure Prices where
  push : Nat
  pop : Nat
  comparison : Nat

def Prices.work (p : Prices) {S : Type} (run : Priority.Worklist.Run S) : Nat :=
  p.push * run.pushes + p.pop * run.pops + p.comparison * run.charge

def Prices.budget (p : Prices) (volume : Nat) : Nat :=
  p.push * volume + p.pop * volume +
    p.comparison * ((1 + 3 * Nat.log 2 (volume + 1)) * volume)

theorem Prices.budget_mono (p : Prices) : _root_.Monotone p.budget := by
  intro a b hab
  have hlog : Nat.log 2 (a + 1) ≤ Nat.log 2 (b + 1) :=
    Nat.log_mono_right (Nat.add_le_add_right hab 1)
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ hab) (Nat.mul_le_mul_left _ hab))
    (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hlog) 1) hab))

theorem Measured.work_le [Fintype K] [DecidableEq K] {r : Routing K V E} {store : Store K V}
    {result : Priority.Worklist.Run store.State} (h : r.Measured store result) (p : Prices) :
    p.work result ≤ p.budget r.volume :=
  Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ h.1) (Nat.mul_le_mul_left _ h.2.1))
    (Nat.mul_le_mul_left _ h.2.2)

end Engine.Routing
