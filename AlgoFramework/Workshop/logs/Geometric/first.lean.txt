import Engine.Blocks
import Engine.Automatic

namespace Workshop.Geometric

open Engine Formalgo

abbrev euclid : Iteration (ℕ × ℕ) ℕ where
  test := Prod.snd
  next := fun s => (s.2, s.1 % s.2)
  result := Prod.fst

def spec : IOSpec (ℕ × ℕ) ℕ :=
  ⟨fun s y => y = Nat.gcd s.1 s.2⟩

theorem correct : euclid.Solves spec (fun s => 2 * s.2.size) := by
  apply euclid.byHalving spec 2 Prod.snd
  · intro s h
    change s.2 = 0 at h
    change s.1 = Nat.gcd s.1 s.2
    simp [h]
  · intro s _ y hy
    change y = Nat.gcd s.2 (s.1 % s.2) at hy
    change y = Nat.gcd s.1 s.2
    calc
      y = Nat.gcd s.2 (s.1 % s.2) := hy
      _ = Nat.gcd (s.1 % s.2) s.2 := Nat.gcd_comm ..
      _ = Nat.gcd s.2 s.1 := (Nat.gcd_rec ..).symm
      _ = Nat.gcd s.1 s.2 := Nat.gcd_comm ..
  · intro s h
    exact h
  · intro s
    change s.2 ≠ 0 → s.1 % s.2 ≠ 0 → 2 * (s.2 % (s.1 % s.2)) < s.2
    intro hb
    generalize hr : s.1 % s.2 = r
    intro hn
    have hlt : r < s.2 := hr ▸ Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
    by_cases hhalf : 2 * r ≤ s.2
    · have hmod := Nat.mod_lt s.2 (Nat.pos_of_ne_zero hn)
      omega
    · have hsub : s.2 - r < r := by omega
      rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hlt), Nat.mod_eq_of_lt hsub]
      omega

derive_machine fast from correct
derive_machine many from correct.batch

end Workshop.Geometric
