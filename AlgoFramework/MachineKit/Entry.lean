import Engine.KernelMap
import MachineKit.Pass
import MachineKit.Certificate
import MachineKit.Growth
import MachineKit.Output
import MachineKit.Loader

/-! Package a local implementation once. The final statement pays for
reading all input, the algorithm's own bound, and a constant. Writing
the answer is paid for by the allocations in the very same execution. -/
namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout

variable {A B : Type} [Layout A] [Layout B]
  [Formalgo.Code A Nat] [r : Loader A] {p : Kernel A B} {limit : Nat}
  {C : Type} [Formalgo.Code C Nat] {f : B → C}

private def close (main : Stmt) : Prog :=
  {mainLocals := main.maxVar, main := main}

def Pass.emit (c : Pass p limit) (output : Output limit f) : Prog :=
  close (.seq (.seq (r.read 0) c.stmt) output.stmt)

theorem Pass.emit_formed (c : Pass p limit) (output : Output limit f) : (c.emit output).wf :=
  ⟨le_rfl, ⟨⟨r.formed _, c.formed⟩, output.formed⟩, by simp [emit, close]⟩

abbrev Pass.program [Formalgo.Code B Nat] [Writer B] (c : Pass p limit) : Prog :=
  c.emit (Field.root B limit).output

theorem Pass.wellFormed [Formalgo.Code B Nat] [Writer B] (c : Pass p limit) : c.program.wf :=
  c.emit_formed _

/-- The additive input term is required only once at the outer boundary,
irrespective of how many internal calls use the data. -/
def total (budget : A → Nat) (x : A) := budget x + (words x).length + 1

def capacity (limit : Nat) (x : A) :=
  inputMetric x + limit + count (A := A) + 2

theorem Loader.time_bound {a b c i j k n : Nat}
    (init : i + j ≤ (a + b) * n) (final : k ≤ c * (i + j + 1)) (hn : 1 ≤ n) :
    i + j + k ≤ (a + b + c * (a + b + 1)) * n := by
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul (a+b) 1, Nat.one_mul]
  exact Nat.add_le_add init (final.trans (Nat.mul_le_mul_left c (Nat.add_le_add init hn)))

/-- Both storage implementations start from the same encoded input,
initial cap and loaded state. -/
theorem Loader.initialize (limit : Nat) (x : A) :
    let W := capacity (limit + r.reserve) x
    ∃ s i, Exec [] W (r.read 0) ⟨Env.empty, [], words x, []⟩ s i ∧
      i ≤ r.factor * ((words x).length + 1) ∧ Resident limit W x s := by
  let st : State := ⟨Env.empty, [], words x, []⟩
  let W := capacity (limit + r.reserve) x
  have room : limit + 1 < W := by unfold W capacity; omega
  have space : st.heap.length + count (A := A) < W := by
    simp only [st, List.length_nil, W, capacity]
    omega
  have fits (n : Nat) (h : n ∈ words x) : n < W := by
    have := le_inputMetric x h
    unfold W capacity
    omega
  have reserve : r.reserve < W := by unfold W capacity; omega
  have size : (words x).length < W := by
    have h : (words x).length ≤ inputMetric x := length_le_inputMetric x
    unfold W capacity
    omega
  obtain ⟨s, i, hr, readCost, hi, ho, hh, _, span, cap, bounded⟩ :=
    r.sound (x := x) (st := st) (b := 0) (rest := []) (by omega) reserve size space
      (List.append_nil _).symm fits
  change s.heap = arrays x at hh
  have input : Resident limit W x s := by
    refine ⟨room, hi, ho, hh, ?_, ?_, cap, ?_⟩
    · rw [hh, blocks]
      exact (Nat.le_add_left _ _).trans_lt space
    · rwa [hh]
    · intro k hk
      have v := span k hk
      rwa [Nat.zero_add] at v
  exact ⟨s,i,hr,readCost,input⟩

variable {goal : A → C → Prop} {budget : A → Nat}

private theorem realizes (c : Pass p limit) (w : Output limit f)
    (solves : p.Solves (fun x y => goal x (f y)) budget) :
    AlgoIR.Realizes (c.emit w) ⟨goal⟩
      (fun x => c.range.eval (capacity (limit + r.reserve) x) (budget x))
      (fun x => (r.factor + c.factor + w.factor * (r.factor + c.factor + 1)) * total budget x) := by
  intro x
  obtain ⟨y, steps, run, post, time⟩ := solves x
  let st : State := ⟨Env.empty, [], words x, []⟩
  let W := capacity (limit + r.reserve) x
  obtain ⟨s, i, hr, readCost, input⟩ := Loader.initialize limit x
  obtain ⟨t, j, hc, endState, work⟩ := c.sound run input
  have le := c.range.mono (le_refl W) time
  have output := endState.widen le
  have blank : {t with outStream := []} = t := by rw [← output.output]
  obtain ⟨u, k, hw, writeCost, iu, ou, _⟩ :=
    w.sound (x := y) (st := t) (by rw [blank]; exact output)
  have initialRun := Exec.seq (widen_exec hr (c.range.covers W (budget x))) (widen_exec hc le)
  refine ⟨f y, u, _, Exec.seq initialRun hw, ?_, iu.trans output.input, ?_, post⟩
  · have heap : heapWords t.heap ≤ i + j := by
      simpa only [st, heapWords, List.map_nil, List.sum_nil, Nat.zero_add]
        using initialRun.heapWords_le
    apply Loader.time_bound _
      (writeCost.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right heap _)))
      (by unfold total; omega)
    rw [Nat.add_mul]
    exact Nat.add_le_add (readCost.trans (Nat.mul_le_mul_left _ (by unfold total; omega)))
      (work.trans (Nat.mul_le_mul_left _ (by unfold total; omega)))
  · rw [ou, output.output, List.nil_append]

instance inputGrowth : Growth (fun x : A => (words x).length) :=
  Growth.of_le (g := inputMetric) length_le_inputMetric

theorem Pass.observe (c : Pass p limit) (w : Output limit f) [Growth budget]
    (h : p.Solves (fun x y => goal x (f y)) budget) :
    Portable.Certificate (c.emit w) ⟨goal⟩ (total budget) := by
  let fac := r.factor + c.factor + w.factor * (r.factor + c.factor + 1)
  let cap := fun x : A => c.range.eval (capacity (limit + r.reserve) x) (budget x)
  refine ⟨c.emit_formed w, cap, (fun x => fac * total budget x), fac, ?_, ?_,
    realizes c w h, fun _ => le_rfl⟩
  · intro x
    apply le_trans _ (c.range.covers _ _)
    unfold capacity
    omega
  · letI : Growth (capacity (A := A) (limit + r.reserve)) := by unfold capacity; infer_instance
    letI : Growth (total budget) := by unfold total; infer_instance
    letI : Growth cap := c.range.small inferInstance inferInstance
    exact Growth.combine (f := cap) (g := fun x => fac * total budget x)

theorem Pass.mapCertificate (c : Pass p limit) (w : Output limit f) [Growth budget]
    (h : (p.map f).Solves goal budget) :
    Portable.Certificate (c.emit w) ⟨goal⟩ (total budget) :=
  c.observe w h.beforeMap

/-- Compute a final value while the working storage is still available.
Only the value, never the private working state, is written. -/
theorem Pass.returning [Layout C] [Writer C] [Growth budget] (h : (p.map f).Solves goal budget)
    (c : Pass (p.thenDo (.act (fun x => (x, f x)))) limit) :
    Portable.Certificate (c.emit (Field.root (B × C) limit).snd.output) ⟨goal⟩ (total budget) := by
  apply c.observe (goal := goal)
  intro x
  obtain ⟨_, _, ⟨y, i, j, run, ⟨rfl, rfl⟩, rfl⟩, valid, time⟩ := h x
  exact ⟨(y, f y), i + 1, ⟨y, i, 1, run, ⟨rfl,rfl⟩, rfl⟩, valid, time⟩

variable [Formalgo.Code B Nat] [Writer B] {all : A → B → Prop}

theorem Pass.certificate (c : Pass p limit) [Growth budget] (h : p.Solves all budget) :
    Portable.Certificate c.program ⟨all⟩ (total budget) :=
  c.observe (Field.root B limit).output (goal := all) h

abbrev Compiled.program (c : Compiled p limit) : Prog := c.toPass.program

theorem Compiled.wellFormed (c : Compiled p limit) : c.program.wf := c.toPass.wellFormed

theorem Compiled.certificate (c : Compiled p limit) [Growth budget] (h : p.Solves all budget) :
    Portable.Certificate c.program ⟨all⟩ (total budget) :=
  c.toPass.certificate h

end MachineKit.Control
