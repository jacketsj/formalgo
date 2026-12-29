import Formalgo.Algorithms.ShortestPaths.LLMUnchecked.Machine.Prog
import Formalgo.Algorithms.ShortestPaths.LLMUnchecked.Machine.TD

set_option linter.all false

/-!
# Lists of numbers in and out

LLM-generated; not checked by a human.

For an input list `x` of length `n`, the tape holds `w`, `n` and `x` as triples in cells
`[0, L)`, `L = 3 (n + 2)`, and the output list goes in `[L, N)`, `N = 6 n + 9`. Programs copy `x`
into an array at `A = S + nK`, transform it, and write it out.
-/

namespace Formalgo.Algorithms.ShortestPaths.LLMUnchecked

open Function Cmd

/-! ### Triples -/

theorem getD_append_right' (a b : List ℕ) (i : ℕ) :
    (a ++ b).getD (a.length + i) 0 = b.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_append_left' (a b : List ℕ) {i : ℕ} (hi : i < a.length) :
    (a ++ b).getD i 0 = a.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_of_le' (l : List ℕ) {i : ℕ} (hi : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

theorem tripleNat_cons (v : ℕ) (l : List ℕ) : tripleNat (v :: l) = 1 :: v :: 0 :: tripleNat l := by
  simp [tripleNat]

theorem getD_cons3 (a b c : ℕ) (t : List ℕ) (i : ℕ) :
    (a :: b :: c :: t).getD (i + 3) 0 = t.getD i 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem tripleNat_getD_cons (v : ℕ) (l : List ℕ) (k : ℕ) :
    (tripleNat (v :: l)).getD k 0 =
      if k = 0 then 1 else if k = 1 then v else if k = 2 then 0
      else (tripleNat l).getD (k - 3) 0 := by
  rw [tripleNat_cons]
  rcases k with _ | _ | _ | k <;> simp [List.getD_eq_getElem?_getD]

theorem tripleNat_getD_mul (l : List ℕ) (i : ℕ) :
    (tripleNat l).getD (3 * i) 0 = if i < l.length then 1 else 0 := by
  induction l generalizing i with
  | nil => simp [tripleNat]
  | cons v l ih =>
    rcases i with _ | i
    · simp [tripleNat_cons]
    · rw [tripleNat_cons, show 3 * (i + 1) = 3 * i + 3 by omega, getD_cons3, ih]
      simp

theorem tripleNat_getD_mul_one (l : List ℕ) (i : ℕ) :
    (tripleNat l).getD (3 * i + 1) 0 = if h : i < l.length then l[i] else 0 := by
  induction l generalizing i with
  | nil => simp [tripleNat]
  | cons v l ih =>
    rcases i with _ | i
    · simp [tripleNat_cons]
    · rw [tripleNat_cons, show 3 * (i + 1) + 1 = 3 * i + 1 + 3 by omega, getD_cons3, ih]
      simp

theorem tripleNat_getD_mul_two (l : List ℕ) (i : ℕ) :
    (tripleNat l).getD (3 * i + 2) 0 = 0 := by
  induction l generalizing i with
  | nil => simp [tripleNat]
  | cons v l ih =>
    rcases i with _ | i
    · simp [tripleNat_cons]
    · rw [tripleNat_cons, show 3 * (i + 1) + 2 = 3 * i + 2 + 3 by omega, getD_cons3, ih]

theorem tripleNat_getD_append_right (a b : List ℕ) (i : ℕ) :
    (tripleNat (a ++ b)).getD (3 * a.length + i) 0 = (tripleNat b).getD i 0 := by
  rw [tripleNat_append, show 3 * a.length = (tripleNat a).length by simp, getD_append_right']

theorem tripleNat_getD_append_left (a b : List ℕ) {i : ℕ} (hi : i < 3 * a.length) :
    (tripleNat (a ++ b)).getD i 0 = (tripleNat a).getD i 0 := by
  rw [tripleNat_append, getD_append_left' _ _ (by simpa using hi)]

theorem tripleNat_getD_of_le (l : List ℕ) {i : ℕ} (hi : 3 * l.length ≤ i) :
    (tripleNat l).getD i 0 = 0 :=
  getD_of_le' _ (by simpa using hi)

/-! ### The input -/

section Input

variable {w : ℕ} {x : List ℕ}

theorem ncode_list_nat (x : List ℕ) : ncode x = x.length :: x := by
  rw [ncode_list]; congr 1
  induction x with
  | nil => rfl
  | cons v x ih => rw [List.flatMap_cons, ih, ncode_nat]; rfl

theorem ncode_input (w : ℕ) (x : List ℕ) : ncode (w, x) = w :: x.length :: x := by
  rw [ncode_prod, ncode_nat, ncode_list_nat]; rfl

theorem initMem_list (a : ℕ) :
    initMem w x a = (tripleNat (w :: x.length :: x)).getD a 0 := by
  simp [initMem, ncode_input]

theorem initMem_0 : initMem w x 0 = 1 := by
  simpa [initMem_list] using tripleNat_getD_mul (w :: x.length :: x) 0

theorem initMem_1 : initMem w x 1 = w := by
  simpa [initMem_list] using tripleNat_getD_mul_one (w :: x.length :: x) 0

theorem initMem_2 : initMem w x 2 = 0 := by
  simpa [initMem_list] using tripleNat_getD_mul_two (w :: x.length :: x) 0

theorem initMem_3 : initMem w x 3 = 1 := by
  simpa [initMem_list] using tripleNat_getD_mul (w :: x.length :: x) 1

theorem initMem_4 : initMem w x 4 = x.length := by
  simpa [initMem_list] using tripleNat_getD_mul_one (w :: x.length :: x) 1

theorem initMem_elem {i : ℕ} (hi : i < x.length) : initMem w x (3 * i + 7) = x[i] := by
  have := tripleNat_getD_mul_one (w :: x.length :: x) (i + 2)
  rw [show 3 * (i + 2) + 1 = 3 * i + 7 by omega] at this
  simpa [initMem_list, hi] using this

theorem initMem_high {a : ℕ} (ha : 3 * (x.length + 2) ≤ a) : initMem w x a = 0 := by
  rw [initMem_list, tripleNat_getD_of_le _ (by simpa using ha)]

end Input

/-! ### Computing `S` -/

/-- `S = 6 n + 9 + nK`, into cell `0`. -/
def listSetS : Cmd := seqs [add 0 4 4, add 0 0 4, add 0 0 0, const 2 41, add 0 0 2]

theorem exec_listSetS {B n : ℕ} {m : Mem} (h4 : m 4 = n) (hB : 6 * n + 41 < B) :
    ∃ m', Exec B listSetS m 6 m' ∧ m' 0 = 6 * n + 41 ∧ ∀ a, a ≠ 0 → a ≠ 2 → m' a = m a := by
  have e := Exec.seq (B := B) (m := m) (.add (d := 0) (l := 4) (r := 4) (by omega) (by omega)
    (by omega) (by rw [h4]; omega))
    (.seq (.add (d := 0) (l := 0) (r := 4) (by omega) (by omega) (by omega)
      (by simp [h4]; omega))
    (.seq (.add (d := 0) (l := 0) (r := 0) (by omega) (by omega) (by omega)
      (by simp [h4]; omega))
    (.seq (.const (d := 2) (v := 41) (by omega) (by omega))
    (.seq (.add (d := 0) (l := 0) (r := 2) (by omega) (by omega) (by omega)
      (by simp [h4]; omega))
    (.const (d := 2) (v := 0) (by omega) (by omega))))))
  refine ⟨_, e, ?_, ?_⟩
  · simp [h4]; omega
  · intro a ha hb; simp [ha, hb]

/-! ### Loading the input into the array at `A` -/

/-- One step of loading: `A[i] := vm[va]`, `i += 1`, `va += 3`. -/
def loadBody : Cmd := seqs [vread 14 12, add 13 9 11, store 13 14, add 11 11 3, add 12 12 16,
  less 15 11 4]

/-- Load `x` into `A[0, n)`. -/
def loadLoop : Cmd := seqs [const 11 0, const 12 7, less 15 11 4, loop 15 3 loadBody]

/-- The registers fixed throughout a list program. -/
def ListRegs (S n A : ℕ) (m : Mem) : Prop :=
  Regs S m ∧ m 4 = n ∧ m 8 = 0 ∧ m 9 = A ∧ m 10 = A + n ∧ m 16 = 3

theorem ListRegs.update {S n A r v : ℕ} {m : Mem} (h : ListRegs S n A m)
    (hr : r ≠ 1 ∧ r ≠ 3 ∧ r ≠ 4 ∧ r ≠ 5 ∧ r ≠ 8 ∧ r ≠ 9 ∧ r ≠ 10 ∧ r ≠ 16) :
    ListRegs S n A (Function.update m r v) := by
  obtain ⟨hR, h4, h8, h9, h10, h16⟩ := h
  refine ⟨hR.update ⟨hr.1, hr.2.1, hr.2.2.2.1⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [update_apply, *] <;> omega

theorem ListRegs.of_frame {S n A : ℕ} {m m' : Mem} (h : ListRegs S n A m)
    (hf : ∀ a, a ≠ rT → a ≠ rP → a ≠ 14 → m' a = m a) : ListRegs S n A m' := by
  obtain ⟨⟨h1, h3, h5⟩, h4, h8, h9, h10, h16⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hf _ (by omega) (by omega) (by omega)] <;>
    assumption

set_option maxHeartbeats 1000000 in
-- The proof steps through many memory updates at once.
theorem exec_loadLoop {B S n A : ℕ} {m : Mem} {x : List ℕ} (hn : x.length = n)
    (hR : ListRegs S n A m) (hKS : nK ≤ S) (hA : A = S + nK) (hB : A + n + nK < B)
    (hx : ∀ j < n, vm S m (3 * j + 7) = x[j]!) (hxB : ∀ j < n, x[j]! < B)
    (hxS : 3 * n + 7 < S) :
    ∃ m' k, Exec B loadLoop m k m' ∧ k ≤ 13 * n + 8 ∧ ListRegs S n A m' ∧
      (∀ j < n, vm S m' (A + j) = x[j]!) ∧
      ∀ a, (a < A ∨ A + n ≤ a) → vm S m' a = vm S m a := by
  -- The loop invariant, with `i` iterations done.
  let P : Mem → ℕ → Prop := fun m' s => ∃ i ≤ n, ListRegs S n A m' ∧ m' 11 = i ∧
    m' 12 = 3 * i + 7 ∧ m' 15 = (if i < n then 1 else 0) ∧
    (∀ j < i, vm S m' (A + j) = x[j]!) ∧
    (∀ a, (a < A ∨ A + i ≤ a) → vm S m' a = vm S m a) ∧ s ≤ 13 * i + 3
  let Q : Mem → ℕ → Prop := fun m' s => ListRegs S n A m' ∧
    (∀ j < n, vm S m' (A + j) = x[j]!) ∧
    (∀ a, (a < A ∨ A + n ≤ a) → vm S m' a = vm S m a) ∧ s ≤ 13 * n + 4
  have hloop := Exec.loop_of (B := B) (l := 15) (r := 3) (body := loadBody) P
    (fun m' => n - m' 11) Q (by omega) (by omega)
    (by
      rintro m' s ⟨i, hi, hR', h11, h12, h15, hA', hfr, hs⟩ heq
      obtain ⟨⟨h'1, h'3, h'5⟩, h'4, h'8, h'9, h'10, h'16⟩ := id hR'
      have hlt : i < n := by
        by_contra h; simp [h15, h'3, h] at heq
      obtain ⟨m₁, k₁, e₁, hk₁, hR₁, h₁14, hvm₁, hfr₁⟩ :=
        exec_vread (B := B) (d := 14) (va := 12) hR'.1 (by omega) (by omega) (by omega)
          (by omega) hKS (by omega) (by rw [h12]; omega)
      have hLR₁ : ListRegs S n A m₁ := hR'.of_frame (fun a h1 h2 h3 => hfr₁ a h1 h2 h3)
      have h₁11 : m₁ 11 = i := by rw [hfr₁ 11 (by omega) (by omega) (by omega), h11]
      have h₁12 : m₁ 12 = 3 * i + 7 := by rw [hfr₁ 12 (by omega) (by omega) (by omega), h12]
      have hval : m₁ 14 = x[i]! := by
        rw [h₁14, h12, hfr (3 * i + 7) (.inl (by omega)), hx i hlt]
      obtain ⟨⟨h₁1, h₁3, h₁5⟩, h₁4, h₁8, h₁9, h₁10, h₁16⟩ := id hLR₁
      -- `A[i] := M[14]`, `i += 1`, `va += 3`, compare, and the final `const 2 0`.
      have e := Exec.seq e₁
        (.seq (.add (m := m₁) (d := 13) (l := 9) (r := 11) (by omega) (by omega) (by omega)
          (by omega))
        (.seq (.store (p := 13) (s := 14) (by omega) (by omega))
        (.seq (.add (d := 11) (l := 11) (r := 3) (by omega) (by omega) (by omega) (by memo))
        (.seq (.add (d := 12) (l := 12) (r := 16) (by omega) (by omega) (by omega) (by memo))
        (.seq (.less (d := 15) (l := 11) (r := 4) (by omega) (by omega) (by omega))
          (.const (d := 2) (v := 0) (by omega) (by omega)))))))
      have hvm : ∀ v₁₁ v₁₂ v₁₅ a, vm S (update (update (update (update (update (update m₁ 13
          (m₁ 9 + m₁ 11)) (update m₁ 13 (m₁ 9 + m₁ 11) 13) (update m₁ 13 (m₁ 9 + m₁ 11) 14))
          11 v₁₁) 12 v₁₂) 15 v₁₅) 2 0) a = update (vm S m') (A + i) (x[i]!) a := by
        intro v₁₁ v₁₂ v₁₅ a
        simp (disch := omega) only [Function.update_self, Function.update_of_ne, vm_update_reg,
          vm_update_high]
        rw [hvm₁, h₁9, h₁11, hval]
      refine ⟨_, _, e, ⟨i + 1, by omega, ?_, by memo, by memo, by memo, ?_, ?_, ?_⟩, by memo⟩
      · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> memo
      · intro j hj
        rw [hvm, update_apply]
        split_ifs with h
        · have : j = i := by omega
          subst this; rfl
        · exact hA' j (by omega)
      · intro a ha
        rw [hvm, update_apply, if_neg (by omega)]
        exact hfr a (by omega)
      · omega)
    (by
      rintro m' s ⟨i, hi, hR', h11, h12, h15, hA', hfr, hs⟩ hne
      have hin : i = n := by
        by_contra h
        obtain ⟨⟨_, h'3, _⟩, _⟩ := hR'
        exact hne (by rw [h15, h'3, if_pos (by omega)])
      subst hin
      exact ⟨hR', hA', hfr, by omega⟩)
  obtain ⟨⟨h1, h3, h5⟩, h4, h8, h9, h10, h16⟩ := id hR
  -- The start: `i := 0`, `va := 7`, compare.
  have c₁ := Exec.const (B := B) (m := m) (d := 11) (v := 0) (by omega) (by omega)
  have c₂ := Exec.const (B := B) (m := update m 11 0) (d := 12) (v := 7) (by omega) (by omega)
  have c₃ := Exec.less (B := B) (m := update (update m 11 0) 12 7) (d := 15) (l := 11) (r := 4)
    (by omega) (by omega) (by omega)
  set m₀ := update (update (update m 11 0) 12 7) 15
      (if update (update m 11 0) 12 7 11 < update (update m 11 0) 12 7 4 then 1 else 0) with hm₀
  have hvm₀ : ∀ a, vm S m₀ a = vm S m a := by
    intro a; simp (disch := omega) only [m₀, vm_update_reg]
  have hP₀ : P m₀ 3 := by
    refine ⟨0, by omega, ?_, by simp [m₀], by simp [m₀], ?_, by simp, ?_,
      by omega⟩
    · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [m₀]; memo)
    · simp only [m₀, update_apply]; split_ifs <;> omega
    · intro a _; rw [hvm₀]
  obtain ⟨m₂, k₂, e₂, hR₂, hA₂, hfr₂, hk₂⟩ := hloop m₀ 3 hP₀
  have e₃ := Exec.const (B := B) (m := m₂) (d := 2) (v := 0) (by omega) (by omega)
  refine ⟨_, _, .seq c₁ (.seq c₂ (.seq c₃ (.seq e₂ e₃))), by omega, hR₂.update (by omega), ?_, ?_⟩
  · intro j hj; rw [vm_update_reg (by omega) hKS]; exact hA₂ j hj
  · intro a ha; rw [vm_update_reg (by omega) hKS]; exact hfr₂ a ha

/-! ### Writing the array at `A` out -/

/-- Set `L = 3 n + 6`, write `[1, n, 0]` at `L`, and start the loop. -/
def emitHead : Cmd := seqs [add 17 4 4, add 17 17 4, const 14 6, add 17 17 14, copy 12 17,
  vwrite 12 3, add 12 12 3, vwrite 12 4, add 12 12 3, vwrite 12 8, add 12 12 3, const 11 0,
  less 15 11 4]

/-- Write `[1, A[i], 0]` at `va`. -/
def emitBody : Cmd := seqs [vwrite 12 3, add 12 12 3, add 13 9 11, load 14 13, vwrite 12 14,
  add 12 12 3, vwrite 12 8, add 12 12 3, add 11 11 3, less 15 11 4]

/-- Write `n` and `A[0, n)` as triples from `L = 3 n + 6`. -/
def emitLoop : Cmd := seq emitHead (loop 15 3 emitBody)

set_option maxHeartbeats 1000000 in
-- The proof steps through many memory updates at once.
theorem exec_emitLoop {B S n A : ℕ} {m : Mem} {ys : List ℕ} (hn : ys.length = n)
    (hR : ListRegs S n A m) (hKS : nK ≤ S) (hA : A = S + nK) (hB : A + n + nK < B)
    (hys : ∀ j < n, vm S m (A + j) = ys[j]!) (hyB : ∀ j < n, ys[j]! < B)
    (hNS : 6 * n + 9 ≤ S) :
    ∃ m' k, Exec B emitLoop m k m' ∧ k ≤ 30 * n + 60 ∧ ListRegs S n A m' ∧
      (∀ a, 3 * n + 6 ≤ a → a < 6 * n + 9 →
        vm S m' a = (tripleNat (n :: ys)).getD (a - (3 * n + 6)) 0) ∧
      ∀ a, (a < 3 * n + 6 ∨ 6 * n + 9 ≤ a) → vm S m' a = vm S m a := by
  obtain ⟨⟨h1, h3, h5⟩, h4, h8, h9, h10, h16⟩ := id hR
  suffices h : Runs B emitLoop m fun m' k => ListRegs S n A m' ∧
      (∀ a, 3 * n + 6 ≤ a → a < 6 * n + 9 →
        vm S m' a = (tripleNat (n :: ys)).getD (a - (3 * n + 6)) 0) ∧
      (∀ a, (a < 3 * n + 6 ∨ 6 * n + 9 ≤ a) → vm S m' a = vm S m a) ∧ k ≤ 30 * n + 60 by
    obtain ⟨m', k, e, hq1, hq2, hq3, hq4⟩ := h; exact ⟨m', k, e, hq4, hq1, hq2, hq3⟩
  rstep
  -- The head.
  rstep; rstep; rstep; rstep; rstep; rstep; rstep; rstep; rstep; rstep; rstep
  refine Runs.vwrite (S := S) ⟨by rs, by rs, by rs⟩ (by omega) (by omega) (by omega) (by omega)
    hKS (by omega) (by rs) ?_
  intro m₆ k₆ hk₆ hR₆ hvm₆ hfr₆
  rstep; rstep; rstep
  refine Runs.vwrite (S := S) ⟨by rs, by rs, by rs⟩ (by omega) (by omega) (by omega) (by omega)
    hKS (by omega) (by rs) ?_
  intro m₈ k₈ hk₈ hR₈ hvm₈ hfr₈
  rstep; rstep; rstep
  refine Runs.vwrite (S := S) ⟨by rs, by rs, by rs⟩ (by omega) (by omega) (by omega) (by omega)
    hKS (by omega) (by rs) ?_
  intro m₁₀ k₁₀ hk₁₀ hR₁₀ hvm₁₀ hfr₁₀
  rstep; rstep; rstep; rstep; rstep; rstep; rstep
  -- The loop invariant, with `i` triples written after the first.
  let P : Mem → ℕ → Prop := fun m' s => ∃ i ≤ n, ListRegs S n A m' ∧ m' 11 = i ∧
    m' 12 = 3 * n + 9 + 3 * i ∧ m' 15 = (if i < n then 1 else 0) ∧
    (∀ a, 3 * n + 6 ≤ a → a < 3 * n + 9 + 3 * i →
      vm S m' a = (tripleNat (n :: ys)).getD (a - (3 * n + 6)) 0) ∧
    (∀ a, (a < 3 * n + 6 ∨ 3 * n + 9 + 3 * i ≤ a) → vm S m' a = vm S m a) ∧ s ≤ 30 * i
  refine Runs.loop P (fun m' => n - m' 11) (by omega) (by omega) ?_ ?_ ?_
  · -- One iteration.
    rintro m' s ⟨i, hi, hR', h11, h12, h15, hdone, hfr, hs⟩ heq
    obtain ⟨⟨h'1, h'3, h'5⟩, h'4, h'8, h'9, h'10, h'16⟩ := id hR'
    have hlt : i < n := by by_contra h; simp [h15, h'3, h] at heq
    rstep
    refine Runs.vwrite (S := S) ⟨by rs, by rs, by rs⟩ (by omega) (by omega) (by omega)
      (by omega) hKS (by omega) (by rs) ?_
    intro m₁ k₁ hk₁ hR₁ hvm₁ hfr₁
    rstep; rstep; rstep; rstep; rstep; rstep; rstep
    refine Runs.vwrite (S := S) ⟨by rs, by rs, by rs⟩ (by omega) (by omega) (by omega)
      (by omega) hKS (by omega) (by rs) ?_
    intro m₅ k₅ hk₅ hR₅ hvm₅ hfr₅
    rstep; rstep; rstep
    refine Runs.vwrite (S := S) ⟨by rs, by rs, by rs⟩ (by omega) (by omega) (by omega)
      (by omega) hKS (by omega) (by rs) ?_
    intro m₇ k₇ hk₇ hR₇ hvm₇ hfr₇
    rstep; rstep; rstep; rstep; rstep; rstep; rstep
    have hval : m₁ (A + i) = ys[i]! := by
      have h := congrFun hvm₁ (A + i)
      rw [vm_high hKS (by omega), update_apply, if_neg (by rw [h12]; omega),
        hfr _ (.inr (by omega)), hys i hlt] at h
      exact h
    refine ⟨⟨i + 1, by omega, ⟨⟨by rs, by rs, by rs⟩, by rs, by rs, by rs, by rs, by rs⟩, by rs,
      by rs, by rs, ?_, ?_, by omega⟩, by rs⟩
    · intro a ha1 ha2
      simp (disch := omega) only [*]
      simp only [update_apply]
      split_ifs with e₂ e₁ e₀
      · subst e₂
        rw [show 3 * n + 9 + 3 * i + 1 + 1 - (3 * n + 6) = 3 * (i + 1) + 2 by omega,
          tripleNat_getD_mul_two]
      · subst e₁
        rw [show 3 * n + 9 + 3 * i + 1 - (3 * n + 6) = 3 * (i + 1) + 1 by omega,
          tripleNat_getD_mul_one]
        have := hval; rw [hA] at this
        simpa [hn, hlt] using this
      · subst e₀
        rw [show 3 * n + 9 + 3 * i - (3 * n + 6) = 3 * (i + 1) by omega, tripleNat_getD_mul]
        simp [hn, hlt]
      · exact hdone a ha1 (by omega)
    · intro a ha
      simp (disch := omega) only [*]
      simp only [update_apply]
      split_ifs <;> first | omega | exact hfr a (by omega)
  · -- The exit.
    rintro m' s ⟨i, hi, hR', h11, h12, h15, hdone, hfr, hs⟩ hne
    have hin : i = n := by
      by_contra h
      obtain ⟨⟨_, h'3, _⟩, _⟩ := hR'
      exact hne (by rw [h15, h'3, if_pos (by omega)])
    subst hin
    exact ⟨hR', fun a ha1 ha2 => hdone a ha1 (by omega), fun a ha => hfr a (by omega), by omega⟩
  · -- The start.
    refine ⟨0, by omega, ⟨⟨by rs, by rs, by rs⟩, by rs, by rs, by rs, by rs, by rs⟩, by rs, by rs,
      by rs, ?_, ?_, by omega⟩
    · intro a ha1 ha2
      simp (disch := omega) only [*]
      simp only [update_apply, tripleNat_getD_cons]
      split_ifs <;> first | rfl | omega
    · intro a ha
      simp (disch := omega) only [*]
      simp only [update_apply]
      split_ifs <;> first | rfl | omega

end Formalgo.Algorithms.ShortestPaths.LLMUnchecked
