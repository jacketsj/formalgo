import Engine.KernelMap

/-! Thread a saturating work clock through a kernel. After the clock
runs out, the computation may return a fallback value, but must finish
with bounded work. Before exhaustion it preserves the original result. -/

namespace Engine.Kernel

/-- A clocked implementation of a kernel. Dry runs take constant work
even on arguments that do not have an original terminating run. -/
structure Fuel {A B : Type} (p : Kernel A B)
    (q : Kernel (A × Nat) (B × Nat)) (factor : Nat) : Prop where
  dry : ∀ x, ∃ y j, q.run (x, 0) (y, 0) j ∧ j ≤ factor
  run : ∀ {x y k}, p.run x y k → ∀ n : Nat,
    ∃ z j, q.run (x, n) (z, n - k) j ∧ (k < n → z = y) ∧
      j ≤ factor * (min n k + 1)

namespace Fuel

variable {A B C : Type} {p : Kernel A B} {q : Kernel (A × Nat) (B × Nat)}
  {c d : Nat}

private theorem overhead {j c m n extra total : Nat}
    (h : j ≤ c * (m + 1)) (hm : m ≤ n) (rate : c + extra ≤ total) :
    j + extra ≤ total * (n + 1) := by
  calc
    j + extra ≤ c * (n + 1) + extra :=
      Nat.add_le_add_right (Nat.le_trans h (Nat.mul_le_mul_left c (Nat.add_le_add_right hm 1))) _
    _ ≤ (c + extra) * (n + 1) := by
      rw [Nat.add_mul, Nat.mul_succ extra]
      omega
    _ ≤ total * (n + 1) := Nat.mul_le_mul_right _ rate

/-- Charge one unit to the clock, with saturating subtraction. -/
theorem act (f : A → B) :
    Fuel (Kernel.act f) (Kernel.act (fun x : A × Nat => (f x.1, x.2 - 1))) 1 where
  dry x := ⟨f x, 1, ⟨rfl, rfl⟩, le_rfl⟩
  run := by
    rintro x _ _ ⟨rfl, rfl⟩ n
    exact ⟨f x, 1, ⟨rfl, rfl⟩, fun _ => rfl, by simp⟩

/-- If the first run exhausts the clock, the second can still be
executed on its possibly arbitrary result using the dry-run law. -/
theorem thenDo {r : Kernel B C} {s : Kernel (B × Nat) (C × Nat)}
    (h : Fuel p q c) (next : Fuel r s d) :
    Fuel (p.thenDo r) (q.thenDo s) (c + d) where
  dry x := by
    obtain ⟨y, i, hi, hb⟩ := h.dry x
    obtain ⟨z, j, hj, hd⟩ := next.dry y
    exact ⟨z, i + j, ⟨(y, 0), i, j, hi, hj, rfl⟩, Nat.add_le_add hb hd⟩
  run := by
    rintro x z _ ⟨y, i, j, hp, hr, rfl⟩ n
    obtain ⟨a, k, ha, eq, hk⟩ := h.run hp n
    have hfirst := Nat.le_trans hk (Nat.mul_le_mul_left c
      (show min n i + 1 ≤ min n (i + j) + 1 by omega))
    by_cases live : i < n
    · have he := eq live
      subst a
      obtain ⟨b, l, hb, equal, hl⟩ := next.run hr (n - i)
      have hlast := Nat.le_trans hl (Nat.mul_le_mul_left d
        (show min (n - i) j + 1 ≤ min n (i + j) + 1 by omega))
      refine ⟨b, k + l, ?_, fun hn => equal (by omega), ?_⟩
      · rw [← Nat.sub_sub]
        exact ⟨(y, n - i), k, l, ha, hb, rfl⟩
      · rw [Nat.add_mul]
        exact Nat.add_le_add hfirst hlast
    · have exhausted : n - i = 0 := by omega
      rw [exhausted] at ha
      obtain ⟨b, l, hb, hl⟩ := next.dry a
      have hlast := Nat.le_trans hl (Nat.le_mul_of_pos_right d
        (show 0 < min n (i + j) + 1 by omega))
      refine ⟨b, k + l, ?_, fun hn => False.elim (live (by omega)), ?_⟩
      · rw [show n - (i + j) = 0 by omega]
        exact ⟨(a, 0), k, l, ha, hb, rfl⟩
      · rw [Nat.add_mul]
        exact Nat.add_le_add hfirst hlast

/-- Pay for the test before executing the chosen branch. -/
theorem branch {r : Kernel A B} {s : Kernel (A × Nat) (B × Nat)}
    (h : Fuel p q c) (next : Fuel r s d) (g : A → Prop) :
    Fuel (Kernel.branch g p r)
      ((Kernel.act (fun x : A × Nat => (x.1, x.2 - 1))).thenDo
        (Kernel.branch (fun x => g x.1) q s)) (c + d + 2) where
  dry x := by
    by_cases hg : g x
    · obtain ⟨y, j, hr, hj⟩ := h.dry x
      exact ⟨y, 1 + (1 + j), ⟨(x, 0), 1, 1 + j, ⟨rfl, rfl⟩,
        Or.inl ⟨hg, j, hr, rfl⟩, rfl⟩, by omega⟩
    · obtain ⟨y, j, hr, hj⟩ := next.dry x
      exact ⟨y, 1 + (1 + j), ⟨(x, 0), 1, 1 + j, ⟨rfl, rfl⟩,
        Or.inr ⟨hg, j, hr, rfl⟩, rfl⟩, by omega⟩
  run := by
    rintro x y _ (⟨hg, i, hp, rfl⟩ | ⟨hg, i, hp, rfl⟩) n
    · obtain ⟨z, j, hr, eq, hj⟩ := h.run hp (n - 1)
      refine ⟨z, 1 + (1 + j), ?_, fun hn => eq (by omega), ?_⟩
      · rw [show n - (1 + i) = n - 1 - i by omega]
        exact ⟨(x, n - 1), 1, 1 + j, ⟨rfl, rfl⟩, Or.inl ⟨hg, j, hr, rfl⟩, rfl⟩
      · have paid := overhead hj (show min (n - 1) i ≤ min n (1 + i) by omega)
          (show c + 2 ≤ c + d + 2 by omega)
        omega
    · obtain ⟨z, j, hr, eq, hj⟩ := next.run hp (n - 1)
      refine ⟨z, 1 + (1 + j), ?_, fun hn => eq (by omega), ?_⟩
      · rw [show n - (1 + i) = n - 1 - i by omega]
        exact ⟨(x, n - 1), 1, 1 + j, ⟨rfl, rfl⟩, Or.inr ⟨hg, j, hr, rfl⟩, rfl⟩
      · have paid := overhead hj (show min (n - 1) i ≤ min n (1 + i) by omega)
          (show d + 2 ≤ c + d + 2 by omega)
        omega

/-- A loop's final decrement pays for its failed guard test. The inner
loop runs only while both the clock and the original guard allow it. -/
private theorem loopTrace {p : Kernel A A} {q : Kernel (A × Nat) (A × Nat)}
    (h : Fuel p q c) (g : A → Prop) {x y : A} {k : Nat} (hr : Repeat g p x y k) (n : Nat) :
    ∃ z m j, Repeat (fun x : A × Nat => 0 < x.2 ∧ g x.1)
        ((Kernel.act (fun x : A × Nat => (x.1, x.2 - 1))).thenDo q) (x, n) (z, m) j ∧
      m - 1 = n - k ∧ (k < n → z = y) ∧
      j + 1 ≤ (c + 2) * (min n k + 1) := by
  induction hr generalizing n with
  | @stop x hg =>
    refine ⟨x, n, 1, Repeat.stop (fun h => hg h.2), rfl, fun _ => rfl, ?_⟩
    exact Nat.le_trans (by omega : 1 + 1 ≤ c + 2)
      (Nat.le_mul_of_pos_right _ (by omega))
  | @step x y z i j hg hb ht ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨x, 0, 1, Repeat.stop (by simp), by omega, by omega, by simp⟩
    have positive : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨a, k, ha, eq, hk⟩ := h.run hb (n - 1)
    have bodyRun :
        ((Kernel.act (fun x : A × Nat => (x.1, x.2 - 1))).thenDo q).run
          (x, n) (a, n - 1 - i) (1 + k) :=
      ⟨(x, n - 1), 1, k, ⟨rfl, rfl⟩, ha, rfl⟩
    by_cases live : i < n - 1
    · have equal := eq live
      subst a
      obtain ⟨b, m, l, hr, hc, result, hl⟩ := ih (n - 1 - i)
      refine ⟨b, m, 1 + (1 + k) + l, Repeat.step ⟨positive, hg⟩ bodyRun hr,
        ?_, fun hn => result (by omega), ?_⟩
      · rw [hc]
        omega
      · have bodyPaid := overhead hk (Nat.le_refl (min (n - 1) i))
          (show c + 2 ≤ c + 2 by rfl)
        have split : min n (1 + i + j) + 1 =
            (min (n - 1) i + 1) + (min (n - 1 - i) j + 1) := by omega
        rw [split, Nat.mul_add]
        omega
    · have exhausted : n - 1 - i = 0 := by omega
      rw [exhausted] at bodyRun
      refine ⟨a, 0, 1 + (1 + k) + 1, Repeat.step ⟨positive, hg⟩ bodyRun
        (Repeat.stop (by simp)), by omega, fun h => False.elim (live (by omega)), ?_⟩
      have minBody : min (n - 1) i + 1 = n := by omega
      have minLoop : min n (1 + i + j) = n := by omega
      rw [minBody] at hk
      rw [minLoop, Nat.add_mul, Nat.mul_succ c, Nat.mul_succ 2]
      omega

theorem loop {p : Kernel A A} {q : Kernel (A × Nat) (A × Nat)}
    (h : Fuel p q c) (g : A → Prop) :
    Fuel (Kernel.loop g p)
      ((Kernel.loop (fun x : A × Nat => 0 < x.2 ∧ g x.1)
        ((Kernel.act (fun x : A × Nat => (x.1, x.2 - 1))).thenDo q)).map
        (fun x => (x.1, x.2 - 1))) (c + 2) where
  dry x := ⟨x, 2, ⟨(x, 0), 1, 1, Repeat.stop (by simp), ⟨rfl, rfl⟩, rfl⟩, by omega⟩
  run := by
    intro x y k hr n
    obtain ⟨z, m, j, ht, hc, eq, hj⟩ := loopTrace h g hr n
    exact ⟨z, j + 1, ⟨(z, m), j, 1, ht, ⟨by simp [hc], rfl⟩, rfl⟩, eq, hj⟩

/-- Thread the clock through the first field while retaining a frame. -/
theorem first (h : Fuel p q c) (C : Type) :
    Fuel (p.first C)
      (((q.first C).prepare (fun x : (A × C) × Nat => ((x.1.1, x.2), x.1.2))).map
        (fun y => ((y.1.1, y.2), y.1.2))) (c + 2) where
  dry := by
    rintro ⟨x, w⟩
    obtain ⟨y, j, hr, hj⟩ := h.dry x
    exact ⟨(y, w), 1 + j + 1, ⟨((y, 0), w), 1 + j, 1,
      ⟨((x, 0), w), 1, j, ⟨rfl, rfl⟩, ⟨hr, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
      by omega⟩
  run := by
    rintro ⟨x, w⟩ ⟨y, w'⟩ k ⟨hr, eq⟩ n
    change w' = w at eq
    subst w'
    obtain ⟨z, j, ht, he, hj⟩ := h.run hr n
    refine ⟨(z, w), 1 + j + 1, ⟨((z, n - k), w), 1 + j, 1,
      ⟨((x, n), w), 1, j, ⟨rfl, rfl⟩, ⟨ht, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
      fun hn => by rw [he hn], ?_⟩
    have paid := overhead hj (Nat.le_refl (min n k)) (show c + 2 ≤ c + 2 by rfl)
    omega

/-- Thread the clock through the second field while retaining a frame. -/
theorem second (h : Fuel p q c) (C : Type) :
    Fuel (p.second C)
      (((q.second C).prepare (fun x : (C × A) × Nat => (x.1.1, x.1.2, x.2))).map
        (fun y => ((y.1, y.2.1), y.2.2))) (c + 2) where
  dry := by
    rintro ⟨w, x⟩
    obtain ⟨y, j, hr, hj⟩ := h.dry x
    exact ⟨(w, y), 1 + j + 1, ⟨(w, y, 0), 1 + j, 1,
      ⟨(w, x, 0), 1, j, ⟨rfl, rfl⟩, ⟨hr, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
      by omega⟩
  run := by
    rintro ⟨w, x⟩ ⟨w', y⟩ k ⟨hr, eq⟩ n
    change w' = w at eq
    subst w'
    obtain ⟨z, j, ht, he, hj⟩ := h.run hr n
    refine ⟨(w, z), 1 + j + 1, ⟨(w, z, n - k), 1 + j, 1,
      ⟨(w, x, n), 1, j, ⟨rfl, rfl⟩, ⟨ht, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl⟩,
      fun hn => by rw [he hn], ?_⟩
    have paid := overhead hj (Nat.le_refl (min n k)) (show c + 2 ≤ c + 2 by rfl)
    omega

end Fuel
end Engine.Kernel
