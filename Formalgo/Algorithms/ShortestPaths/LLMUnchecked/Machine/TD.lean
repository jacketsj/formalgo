import Formalgo.Algorithms.ShortestPaths.LLMUnchecked.Machine.Cmd
import Formalgo.Algorithms.ShortestPaths.LLMUnchecked.Machine.Tape

set_option linter.all false

/-!
# Commands as TD word RAM algorithms

LLM-generated; not checked by a human.

A command `c` is a TD word RAM algorithm. If `c` runs from the memory holding the word size and
the input, and leaves the input followed by the output, the algorithm outputs it.
-/

namespace Formalgo.Algorithms.ShortestPaths.LLMUnchecked

/-- The numbers in an instruction. -/
def NInstr.nums : NInstr → List ℕ
  | .const d v => [d, v]
  | .copy d s => [d, s]
  | .load d p => [d, p]
  | .store p s => [p, s]
  | .halt => []
  | .extension (.apply _ d l r) => [d, l, r]
  | .extension (.equal l r) => [l, r]

/-- Every number in the lines is below `2 ^ W`. -/
def Small (W : ℕ) (lines : List Line) : Prop := ∀ line ∈ lines, ∀ n ∈ line.instr.nums, n < 2 ^ W

instance (W : ℕ) (lines : List Line) : Decidable (Small W lines) := by
  unfold Small; infer_instance

theorem setWidth'_ofNat {W w : ℕ} (h : W ≤ w) {n : ℕ} (hn : n < 2 ^ W) :
    (BitVec.ofNat W n).setWidth' h = BitVec.ofNat w n := by
  apply BitVec.eq_of_toNat_eq
  have : n < 2 ^ w := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) h)
  simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt this]

theorem lift_toWord {W w : ℕ} (h : W ≤ w) {i : NInstr} (hi : ∀ n ∈ i.nums, n < 2 ^ W) :
    WordRAM.liftInstruction h (i.toWord W) = i.toWord w := by
  cases i with
  | extension e =>
    cases e <;> simp_all [WordRAM.liftInstruction, NInstr.toWord, NInstr.nums, RAM.Instruction.map,
      RAM.Arithmetic.map]
  | _ => simp_all [WordRAM.liftInstruction, NInstr.toWord, NInstr.nums, RAM.Instruction.map]

theorem lift_linesProgram {W w : ℕ} (h : W ≤ w) {lines : List Line} (hl : 0 < lines.length)
    (hsmall : Small W lines) :
    (linesProgram W lines hl).map (WordRAM.liftInstruction h) = linesProgram w lines hl := by
  simp only [Program.map, linesProgram]
  congr 1
  funext pc
  exact lift_toWord h (hsmall _ (List.getElem_mem _))

/-- Numbers written as `[1, v, 0]`, over natural numbers. -/
def tripleNat (l : List ℕ) : List ℕ := l.flatMap fun v => [1, v, 0]

@[simp] theorem length_tripleNat (l : List ℕ) : (tripleNat l).length = 3 * l.length := by
  induction l <;> simp_all [tripleNat]; omega

theorem tripleNat_append (a b : List ℕ) : tripleNat (a ++ b) = tripleNat a ++ tripleNat b := by
  simp [tripleNat]

theorem triples_getElem {w : ℕ} (hw : 0 < w) {l : List ℕ} (hl : ∀ v ∈ l, v < 2 ^ w) (i : ℕ)
    (hi : i < (triples w l).length) :
    ((triples w l)[i]).toNat = (tripleNat l).getD i 0 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons v l ih =>
    have hv := hl v (by simp)
    simp only [triples, List.flatMap_cons, triple] at hi ⊢
    rcases i with _ | _ | _ | i
    · simp [tripleNat, BitVec.toNat_one hw]
    · simp [tripleNat, Nat.mod_eq_of_lt hv]
    · simp [tripleNat]
    · have := ih (fun v hv => hl v (by simp [hv])) i (by simp [triples] at hi ⊢; omega)
      simpa [triples, tripleNat] using this

/-- The memory holding the word size and the input. -/
def initMem {Input : Type*} [Code Input ℕ] (w : ℕ) (x : Input) : Mem :=
  fun a => (tripleNat (ncode (w, x))).getD a 0

/-- The TD word RAM algorithm running `c`, written for `W`-bit words. -/
noncomputable def cmdAlgorithm (Input Output : Type*) [Code Input ℕ] (c : Cmd) (W scale : ℕ) :
    TDAlgorithm (fun w => WInstr w) (Fin c.lines.length) Input Output where
  width := W
  program := linesProgram W c.lines (by simp [Cmd.length_lines])
  wordBits x := scale * TDMachine.logInputSize x

/-- The largest of the length and the numbers of a code. -/
def codeMax (l : List ℕ) : ℕ := l.foldr max l.length

theorem le_foldr_max_init (l : List ℕ) (a : ℕ) : a ≤ l.foldr max a := by
  induction l <;> simp_all

theorem le_foldr_max {l : List ℕ} {a v : ℕ} (hv : v ∈ l) : v ≤ l.foldr max a := by
  induction l with
  | nil => simp at hv
  | cons b l ih =>
    rcases List.mem_cons.1 hv with rfl | hv
    · simp
    · simp [ih hv]

theorem length_le_codeMax (l : List ℕ) : l.length ≤ codeMax l := le_foldr_max_init _ _

theorem le_codeMax {l : List ℕ} {v : ℕ} (hv : v ∈ l) : v ≤ codeMax l := le_foldr_max hv

theorem wordSize_spec {Input Output : Type*} [Code Input ℕ] (c : Cmd) (W scale : ℕ) (x : Input) :
    W ≤ (cmdAlgorithm Input Output c W scale).wordSize x ∧
      (codeMax (ncode x) + 1) ^ scale ≤ 2 ^ (cmdAlgorithm Input Output c W scale).wordSize x := by
  refine ⟨le_sup_left, ?_⟩
  set M := codeMax (ncode x)
  have h1 : M + 1 ≤ 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by omega) M
  calc (M + 1) ^ scale ≤ (2 ^ (Nat.log 2 M + 1)) ^ scale := Nat.pow_le_pow_left h1 _
    _ = 2 ^ (scale * (Nat.log 2 M + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ (cmdAlgorithm Input Output c W scale).wordSize x :=
      Nat.pow_le_pow_right (by omega) le_sup_right

section Glue

variable {Input Output : Type*} [Code Input ℕ] [∀ w, Code Input (BitVec w)] [Code Output ℕ]
  [∀ w, Code Output (BitVec w)]

theorem run_halt {w : ℕ} {lines : List Line} {hl : 0 < lines.length} {pc : Fin lines.length}
    (hpc : lines[pc.val]? = some ⟨.halt, 0, 0⟩) (T : Tape (BitVec w) (BitVec w)) :
    (linesProgram w lines hl).run (sem w) 1 ⟨pc, T⟩ = .halted ⟨pc, T⟩ := by
  have : lines[pc.val] = ⟨.halt, 0, 0⟩ := by
    rw [List.getElem?_eq_getElem pc.isLt] at hpc; exact Option.some.inj hpc
  simp [Program.run, Program.step, linesProgram, this, NInstr.toWord, RAM.Instruction.map,
    RAM.semantics]

/-- A command that leaves the input followed by the output gives a TD algorithm with that output,
halting within one more step. -/
theorem outputs_of_exec (c : Cmd) {W scale : ℕ} (hsmall : Small W c.lines) (x : Input)
    (y : Output) (hx : Layout x) (hxs : Skips x) (hy : Layout y) (hyr : ReadsBack y)
    (hw : 0 < (cmdAlgorithm Input Output c W scale).wordSize x)
    (hfit : Fits ((cmdAlgorithm Input Output c W scale).wordSize x) x)
    (hfity : Fits ((cmdAlgorithm Input Output c W scale).wordSize x) y)
    (hlen : 3 * ((ncode ((cmdAlgorithm Input Output c W scale).wordSize x, x)).length +
      (ncode y).length) ≤ 2 ^ (cmdAlgorithm Input Output c W scale).wordSize x)
    {k : ℕ} {m' : Mem}
    (hE : Exec (2 ^ (cmdAlgorithm Input Output c W scale).wordSize x) c
      (initMem ((cmdAlgorithm Input Output c W scale).wordSize x) x) k m')
    (hout : ∀ i < 3 * ((ncode ((cmdAlgorithm Input Output c W scale).wordSize x, x)).length +
      (ncode y).length),
      m' i = (tripleNat (ncode ((cmdAlgorithm Input Output c W scale).wordSize x, x) ++
        ncode y)).getD i 0) :
    Outputs (cmdAlgorithm Input Output c W scale) (tdWordRAM ops) x y ∧
      HaltsWithin (cmdAlgorithm Input Output c W scale) (tdWordRAM ops) x (k + 1) := by
  set A := cmdAlgorithm Input Output c W scale
  set w := A.wordSize x with hwdef
  have hlpos : 0 < c.lines.length := by simp [Cmd.length_lines]
  have hWw : W ≤ w := le_sup_left
  -- Facts about `(w, x)`.
  have hfwx : Fits w (w, x) := fits_prod.2 ⟨fits_nat.2 (Nat.lt_two_pow_self), hfit⟩
  have hlay : Layout (w, x) := (layout_nat w).prod hx
  have hskip : Skips (w, x) := (readsBack_nat w).skips.prod hxs
  have hwx : wcode w (w, x) = triples w (ncode (w, x)) := hlay w hw hfwx
  have hwy : wcode w y = triples w (ncode y) := hy w hw hfity
  -- The start.
  set T₀ := (TapeCoding.standard : TapeCoding (ℕ × Input) Output (BitVec w) (BitVec w)).encode
    (w, x)
  have hT₀ : Corr (initMem w x) T₀ := by
    intro a
    have hlen' : (wcode w (w, x)).length ≤ 2 ^ w := by
      rw [hwx, length_triples]; omega
    rw [standard_encode_read (w, x) hlen' a]
    simp only [initMem]
    change ((wcode w (w, x)).getD a.toNat default).toNat = _
    by_cases ha : a.toNat < (wcode w (w, x)).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some]
      have := triples_getElem hw hfwx a.toNat (by rwa [← hwx])
      rw [← this]
      congr 1
      exact List.getElem_of_eq hwx ha
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rw [hwx, length_triples] at ha
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
      rfl
  -- The run.
  have hprog : (A.atWordSize (tdWordRAM ops) w le_sup_left).program =
      linesProgram w c.lines hlpos := lift_linesProgram hWw hlpos hsmall
  obtain ⟨T', hrun, hT'⟩ := Exec.run (lines := c.lines) (hlines := hlpos) hw hE (s := 0)
    (fun i hi => by simp [Cmd.lines, List.getElem?_append_left (by rwa [Cmd.length_compile] at hi)])
    (by simp [Cmd.length_lines]) hT₀ (pc := ⟨0, hlpos⟩) rfl
  have hhalt := run_halt (hl := hlpos) (pc := ⟨0 + c.size, by simp [Cmd.length_lines]⟩)
    (by simp [Cmd.lines, Cmd.length_compile]) T'
  have hfull : (linesProgram w c.lines hlpos).run (sem w) (k + 1) ⟨⟨0, hlpos⟩, T₀⟩ =
      .halted ⟨⟨0 + c.size, by simp [Cmd.length_lines]⟩, T'⟩ := by
    rw [run_add_of_running hrun, hhalt]
  have hstatus : (Runnable.run A (tdWordRAM ops)).status x (k + 1) =
      .halted ⟨w, ⟨⟨0 + c.size, by simp [Cmd.length_lines]⟩, T'⟩⟩ := by
    change Status.map _ ((Runnable.run (A.atWordSize (tdWordRAM ops) w le_sup_left)
      ((tdWordRAM ops).semantics w)).status (w, x) (k + 1)) = _
    simp only [Runnable.run, hprog]
    change Status.map _ ((linesProgram w c.lines hlpos).run (sem w) (k + 1) ⟨⟨0, hlpos⟩, T₀⟩) = _
    rw [hfull]; rfl
  refine ⟨⟨k + 1, _, hstatus, ?_⟩, ⟨_, hstatus⟩⟩
  -- The output.
  change (TapeCoding.standard : TapeCoding (ℕ × Input) Output (BitVec w) (BitVec w)).decode T' = y
  apply standard_decode hw hskip hyr hfwx hfity T'
  intro i hi
  have hi' : i < 3 * ((ncode (w, x)).length + (ncode y).length) := by
    simp [hwx, hwy] at hi; omega
  apply BitVec.eq_of_toNat_eq
  have hall : ∀ v ∈ ncode (w, x) ++ ncode y, v < 2 ^ w := by
    intro v hv; rcases List.mem_append.1 hv with h | h
    · exact hfwx v h
    · exact hfity v h
  have heq : wcode w (w, x) ++ wcode w y = triples w (ncode (w, x) ++ ncode y) := by
    rw [hwx, hwy, triples_append]
  rw [hT', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hout i hi', List.getElem_of_eq heq,
    triples_getElem hw hall]

/-- `outputs_of_exec`, with the word size named. -/
theorem outputs_of_exec' (c : Cmd) {W scale : ℕ} (hsmall : Small W c.lines) (x : Input)
    (y : Output) (hx : Layout x) (hxs : Skips x) (hy : Layout y) (hyr : ReadsBack y) {w : ℕ}
    (hwdef : (cmdAlgorithm Input Output c W scale).wordSize x = w) (hw : 0 < w)
    (hfit : Fits w x) (hfity : Fits w y)
    (hlen : 3 * ((ncode (w, x)).length + (ncode y).length) ≤ 2 ^ w) {k : ℕ} {m' : Mem}
    (hE : Exec (2 ^ w) c (initMem w x) k m')
    (hout : ∀ i < 3 * ((ncode (w, x)).length + (ncode y).length),
      m' i = (tripleNat (ncode (w, x) ++ ncode y)).getD i 0) :
    Outputs (cmdAlgorithm Input Output c W scale) (tdWordRAM ops) x y ∧
      HaltsWithin (cmdAlgorithm Input Output c W scale) (tdWordRAM ops) x (k + 1) := by
  subst hwdef
  exact outputs_of_exec c hsmall x y hx hxs hy hyr hw hfit hfity hlen hE hout

theorem map_halted {α β : Type*} {f : α → β} {s : Status α} {b : β} (h : s.map f = .halted b) :
    ∃ a, s = .halted a := by
  cases s with
  | running a => simp [Status.map] at h
  | halted a => exact ⟨a, rfl⟩

theorem status_halted_mono {PC I M A V In Out : Type*} [Fintype PC] [TapeMemory M A V]
    {alg : Algorithm PC I Bool A V In Out} {sem : Semantics I Bool M} {x : In} {a b : ℕ}
    {st : Program.State PC M} (h : (Runnable.run alg sem).status x a = .halted st)
    (hab : a ≤ b) : (Runnable.run alg sem).status x b = .halted st :=
  run_halted_of_le (program := alg.program) (semantics := sem) h hab

omit [Code Output ℕ] in
theorem haltsWithin_mono (c : Cmd) {W scale : ℕ} {x : Input} {a b : ℕ}
    (h : HaltsWithin (cmdAlgorithm Input Output c W scale) (tdWordRAM ops) x a) (hab : a ≤ b) :
    HaltsWithin (cmdAlgorithm Input Output c W scale) (tdWordRAM ops) x b := by
  obtain ⟨st, hst⟩ := h
  obtain ⟨st', hst'⟩ := map_halted hst
  refine ⟨⟨_, st'⟩, ?_⟩
  change Status.map _ ((Runnable.run _ _).status _ b) = _
  rw [status_halted_mono hst' hab]
  rfl

end Glue

end Formalgo.Algorithms.ShortestPaths.LLMUnchecked
