import Formalgo.Algorithms.ShortestPaths.LLMUnchecked.Machine.ListIO

set_option linter.all false

/-!
# Algorithms on lists of numbers

LLM-generated; not checked by a human.

A list program loads its input into the array at `A`, runs a core on it, and writes the array out.
If the core computes a permutation `f x` of the array, the program is a TD word RAM algorithm for
`f`.
-/

namespace Formalgo.Algorithms.ShortestPaths.LLMUnchecked

open Function Cmd

/-- `core` turns the list `x` in the array at `A` into `f x` within `t n` steps, leaving the fixed
registers and the memory below `A` alone. -/
def CoreSpec (core : Cmd) (f : List ℕ → List ℕ) (t : ℕ → ℕ) : Prop :=
  ∀ (B S A : ℕ) (m : Mem) (x : List ℕ), ListRegs S x.length A m → nK ≤ S → A = S + nK →
    A + 2 * x.length + nK < B → (∀ v ∈ x, v < B) →
    (∀ j < x.length, vm S m (A + j) = x[j]!) →
    Runs B core m fun m' k => ListRegs S x.length A m' ∧
      (∀ j < x.length, vm S m' (A + j) = (f x)[j]!) ∧ (∀ a < A, vm S m' a = vm S m a) ∧
      k ≤ t x.length

/-- Set the fixed registers, load the input, run `core`, and write the array out. -/
def listBody (core : Cmd) : Cmd :=
  seqs [const 3 1, const 5 32, const 8 0, const 16 3, add 9 1 5, add 10 9 4, loadLoop, core,
    emitLoop]

/-- The list program running `core`. -/
def listProgram (core : Cmd) : Cmd := harness nK listSetS (listBody core)

theorem getElem!_eq_getElem {x : List ℕ} {j : ℕ} (hj : j < x.length) : x[j]! = x[j] := by
  simp [hj]

set_option maxHeartbeats 1000000 in
theorem listBody_runs {core : Cmd} {f : List ℕ → List ℕ} {t : ℕ → ℕ} (hcore : CoreSpec core f t)
    (hf : ∀ x, (f x).Perm x) {B S w : ℕ} {x : List ℕ} (hS : S = 6 * x.length + 41)
    (hB : 8 * x.length + 105 < B) (hxB : ∀ v ∈ x, v < B) {m : Mem} (h1 : m rS = S)
    (hvm : ∀ a, vm S m a = initMem w x a) (hreg : ∀ r, 3 ≤ r → r < nK → m r = initMem w x r) :
    Runs B (listBody core) m fun m' k => m' rS = S ∧
      (∀ a < S, a ≠ 0 → a ≠ 2 →
        vm S m' a = (tripleNat (ncode (w, x) ++ ncode (f x))).getD a 0) ∧
      k ≤ t x.length + 43 * x.length + 80 := by
  set n := x.length with hn
  have hKS : nK ≤ S := by omega
  have h4 : m 4 = n := by rw [hreg 4 (by omega) (by omega), initMem_4]
  clear hreg
  rstep; rstep; rstep; rstep; rstep; rstep; rstep; rstep; rstep; rstep; rstep; rstep
  rstep
  rename_i m₁ hm₁ hf₁ hv₁ m₂ hm₂ hf₂ hv₂ m₃ hm₃ hf₃ hv₃ m₄ hm₄ hf₄ hv₄ m₅ hm₅ hf₅ hv₅ m₆ hm₆ hf₆ hv₆
  have hR₆ : ListRegs S n (S + nK) m₆ := ⟨⟨by rs, by rs, by rs⟩, by rs, by rs, by rs, by rs, by rs⟩
  have hvm₆ : vm S m₆ = vm S m := by rw [hv₆, hv₅, hv₄, hv₃, hv₂, hv₁]
  -- Load.
  obtain ⟨m₇, k₇, e₇, hk₇, hR₇, hA₇, hfr₇⟩ := exec_loadLoop (B := B) (x := x) rfl hR₆ hKS rfl
    (by omega) (fun j hj => by rw [hvm₆, hvm, show 3 * j + 7 = 3 * j + 7 from rfl,
      initMem_elem hj, getElem!_eq_getElem hj])
    (fun j hj => by rw [getElem!_eq_getElem hj]; exact hxB _ (List.getElem_mem hj)) (by omega)
  refine ⟨m₇, k₇, e₇, ?_⟩
  rstep
  -- The core.
  refine Runs.mono (hcore B S (S + nK) m₇ x hR₇ hKS rfl (by omega) hxB hA₇) ?_
  rintro m₈ k₈ ⟨hR₈, hA₈, hfr₈, hk₈⟩
  have hk₈' : k₈ ≤ t n := hk₈
  rstep
  -- Write out.
  have hfn : (f x).length = n := (hf x).length_eq
  have hfB : ∀ j < n, (f x)[j]! < B := by
    intro j hj
    rw [getElem!_eq_getElem (by omega)]
    exact hxB _ ((hf x).subset (List.getElem_mem _))
  obtain ⟨m₉, k₉, e₉, hk₉, hR₉, hout₉, hfr₉⟩ := exec_emitLoop (B := B) (ys := f x) hfn hR₈ hKS rfl
    (by omega) hA₈ hfB (by omega)
  refine ⟨m₉, k₉, e₉, ?_⟩
  refine Runs.seqs_nilV hKS (by omega) ?_
  intro m₁₀ hm₁₀ hf₁₀ hv₁₀
  refine ⟨by rw [hf₁₀ _ (by omega)]; exact hR₉.1.1, ?_, by omega⟩
  intro a ha ha0 ha2
  rw [hv₁₀, ncode_input, ncode_list_nat, hfn]
  by_cases hL : a < 3 * n + 6
  · -- The input, unchanged.
    rw [hfr₉ a (.inl hL), hfr₈ a (by omega), hfr₇ a (.inl (by omega)), hvm₆, hvm, initMem_list,
      show w :: n :: x ++ n :: f x = (w :: n :: x) ++ (n :: f x) from rfl,
      tripleNat_getD_append_left _ _ (by simp; omega)]
  · by_cases hN : a < 6 * n + 9
    · -- The output.
      rw [hout₉ a (by omega) hN,
        show w :: n :: x ++ n :: f x = (w :: n :: x) ++ (n :: f x) from rfl,
        show a = 3 * (w :: n :: x).length + (a - (3 * n + 6)) by simp; omega,
        tripleNat_getD_append_right]
      congr 1; simp; omega
    · -- Blank.
      rw [hfr₉ a (.inr (by omega)), hfr₈ a (by omega), hfr₇ a (.inl (by omega)), hvm₆, hvm,
        initMem_high (by omega), tripleNat_getD_of_le _ (by simp [hfn]; omega)]

theorem cube_gt {n : ℕ} (h : 19 ≤ n) : 8 * n + 105 < (n + 2) ^ 3 := by
  have h1 : 21 * 21 ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 21 * 21 * (n + 2) ≤ (n + 2) * (n + 2) * (n + 2) := Nat.mul_le_mul_right _ h1
  rw [pow_succ, pow_succ, pow_one]
  omega

set_option maxHeartbeats 1000000 in
/-- A list program for a core computing a permutation `f x` outputs `f x`. -/
theorem list_outputs {core : Cmd} {f : List ℕ → List ℕ} {t : ℕ → ℕ} (hcore : CoreSpec core f t)
    (hf : ∀ x, (f x).Perm x) {W scale : ℕ} (hW : 8 ≤ W) (hscale : 3 ≤ scale)
    (hsmall : Small W (listProgram core).lines) (x : List ℕ) :
    Outputs (cmdAlgorithm (List ℕ) (List ℕ) (listProgram core) W scale) (tdWordRAM ops) x (f x) ∧
      HaltsWithin (cmdAlgorithm (List ℕ) (List ℕ) (listProgram core) W scale) (tdWordRAM ops) x
        (t x.length + 43 * x.length + 400) := by
  obtain ⟨hWw, hpow⟩ := wordSize_spec (Output := List ℕ) (listProgram core) W scale x
  generalize hwdef : (cmdAlgorithm (List ℕ) (List ℕ) (listProgram core) W scale).wordSize x = w
    at hWw hpow
  have hncode : ncode x = x.length :: x := ncode_list_nat x
  have hnM : x.length + 1 ≤ codeMax (ncode x) := by
    have := length_le_codeMax (ncode x)
    rw [show (ncode x).length = x.length + 1 by rw [hncode]; rfl] at this
    exact this
  have hxM : ∀ v ∈ x, v ≤ codeMax (ncode x) :=
    fun v hv => le_codeMax (by rw [hncode]; exact .tail _ hv)
  have hM1 : codeMax (ncode x) + 1 ≤ 2 ^ w := le_trans (Nat.le_self_pow (by omega) _) hpow
  have h256 : 256 ≤ 2 ^ w :=
    le_trans (show 256 ≤ 2 ^ 8 by decide) (Nat.pow_le_pow_right (by omega) (le_trans hW hWw))
  have hB : 8 * x.length + 105 < 2 ^ w := by
    by_cases hn19 : x.length < 19
    · omega
    · have h3 : (x.length + 2) ^ 3 ≤ (codeMax (ncode x) + 1) ^ 3 :=
        Nat.pow_le_pow_left (by omega) _
      have h3' : (codeMax (ncode x) + 1) ^ 3 ≤ (codeMax (ncode x) + 1) ^ scale :=
        Nat.pow_le_pow_right (by omega) hscale
      have := cube_gt (n := x.length) (by omega)
      omega
  have hxB : ∀ v ∈ x, v < 2 ^ w := fun v hv => by have := hxM v hv; omega
  have hw : 0 < w := by omega
  have hfn : (f x).length = x.length := (hf x).length_eq
  -- Fits and layouts.
  have hfit : Fits w x := fits_list.2 ⟨by omega, fun a ha => fits_nat.2 (hxB a ha)⟩
  have hfity : Fits w (f x) := fits_list.2 ⟨by omega,
    fun a ha => fits_nat.2 (hxB a ((hf x).subset ha))⟩
  have hlenc : 3 * ((ncode (w, x)).length + (ncode (f x)).length) = 6 * x.length + 9 := by
    rw [ncode_input, ncode_list_nat]; simp [hfn]; omega
  -- The run.
  obtain ⟨m₁, hset, hm₁0, hm₁⟩ := exec_listSetS (B := 2 ^ w) (initMem_4 (w := w) (x := x))
    (by omega)
  obtain ⟨m', k, hE, hk, hout⟩ := exec_harness_vm (B := 2 ^ w) (S := 6 * x.length + 41)
    (N := 6 * x.length + 9)
    (fun a => (tripleNat (ncode (w, x) ++ ncode (f x))).getD a 0)
    (t x.length + 43 * x.length + 80)
    (by omega) (by omega) (by omega) hset hm₁0 hm₁ initMem_0 initMem_2 initMem_3
    (fun a ha => initMem_high (by omega))
    (by rw [ncode_input]; simpa using tripleNat_getD_mul (w :: x.length :: x ++ ncode (f x)) 0)
    (by simpa using tripleNat_getD_mul_two (ncode (w, x) ++ ncode (f x)) 0)
    (fun m hm1 hvm hreg => by
      obtain ⟨m', k, e, h1, hfin, hk⟩ := listBody_runs hcore hf (w := w) (x := x) rfl hB hxB hm1
        hvm hreg
      exact ⟨m', k, e, hk, h1, hfin⟩)
  have := outputs_of_exec' (listProgram core) hsmall x (f x)
    (layout_list fun a _ => layout_nat a) (readsBack_list fun a _ => readsBack_nat a).skips
    (layout_list fun a _ => layout_nat a) (readsBack_list fun a _ => readsBack_nat a) hwdef hw
    hfit hfity (by rw [hlenc]; omega) hE (fun i hi => hout i (by omega))
  exact ⟨this.1, haltsWithin_mono _ this.2 (by omega)⟩

/-- A list program for a core computing `f`, within a time bound. -/
theorem solvableWithin_list {core : Cmd} {f : List ℕ → List ℕ} {t : ℕ → ℕ}
    (hcore : CoreSpec core f t) (hf : ∀ x, (f x).Perm x) {W scale : ℕ} (hW : 8 ≤ W)
    (hscale : 3 ≤ scale) (hsmall : Small W (listProgram core).lines)
    (spec : IOSpec (List ℕ) (List ℕ)) (hspec : ∀ x, spec.valid x (f x)) (time : List ℕ → ℕ)
    (htime : ∀ x, t x.length + 43 * x.length + 400 ≤ time x) :
    (tdWordRAM ops).SolvableWithin spec time :=
  ⟨_, inferInstance, W, (cmdAlgorithm (List ℕ) (List ℕ) (listProgram core) W scale).program, scale,
    fun x => ⟨f x, (list_outputs hcore hf hW hscale hsmall x).1, hspec x⟩,
    fun x => haltsWithin_mono _ (list_outputs hcore hf hW hscale hsmall x).2 (htime x)⟩

end Formalgo.Algorithms.ShortestPaths.LLMUnchecked
