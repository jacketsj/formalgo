import BlockFlow.MaxFlow.Bridge.WideTime

/-! # Exact integral max flow in near-linear time on a logarithmic-word RAM

The machine has one fixed finite control and a fixed program
table. Its input uses low-bit-first binary blocks. This encoding
includes the initialization of the public reserve, the tape,
and blank storage. All these cells enter the time bound.

The uniform tape is the only source of randomness. For a fixed
risk exponent, all valid digit strings have the same time and
width bounds. An accepted answer contains an integral maximum
flow and an equal minimum cut on the original graph.
-/
namespace BlockFlow.MaxFlow
open Engine Engine.Wide Formalgo Formalgo.Lib.IR
open WordFlow WordFlow.Installed

-- Sketch: Fix the interpreter and the installed program first.
-- The risk parameter selects a polynomial stride and common
-- clock. The input metric, including the program table, selects
-- a word size linear in the original bit parameter.
theorem log_word_ram_flow : Installed.LogWordFlow := by
  obtain ⟨H,pc,inst,width,prog,scale,hs,ht⟩ := MachineKit.Wide.compiled
  letI := inst
  let m : SmallProgram pc := ⟨width, prog, fun x => scale * TDMachine.logInputSize x⟩
  obtain ⟨p,hp⟩ := sized_funded
  obtain ⟨K,d,ha⟩ := VM.binaryArithmetic.priced
  refine ⟨p,pc,inst,m,fun a => ?_⟩
  obtain ⟨D,j,hj⟩ := hp a
  obtain ⟨M,b,hm⟩ := smallInput_size p D j
  obtain ⟨C,e,hc⟩ := scale_density D j M b K d H
  refine ⟨D,j,C,e,m.width+scale*(M+1),fun P => ?_⟩
  obtain ⟨_,hl,hr⟩ := hj P
  exact run_bound m (fun _ => le_rfl) hs ht (K := K) (d := d) ha P a _ M _ _ hl (hm P a) hr (hc P)

end BlockFlow.MaxFlow
