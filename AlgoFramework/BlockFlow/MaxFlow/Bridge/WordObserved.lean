import BlockFlow.MaxFlow.Bridge.WordEnvelope
import MachineKit.WordOutputTime

/-! # Observe the answer at a fixed public time

Observe the halted state of one fixed program. Its decoded
value, including rejection, is the random variable in the
probability assertion. The same time works on every tape of
the prescribed length, including all unsuccessful tapes.
-/
namespace BlockFlow.MaxFlow.WordFlow

open Engine Engine.Independent Formalgo Formalgo.Lib.IR
open MachineKit.Control

variable {PC : Type} [Fintype PC]

abbrev ProgramOn (pc : Type) [Fintype pc] :=
  TDAlgorithm Check.Instruction pc Raw Return.Output

noncomputable def observed (m : ProgramOn PC) (P : Input) (a t : ℕ)
    (xs : List (Fin 2)) : Option P.MaxFlowResult :=
  let run := Runnable.run m (tdWordRAM MachineKit.Portable.wordArithmetic)
  match run.status (funded P a xs) t with
  | .running _ => none
  | .halted s => Return.result P (run.output s)

/-- One program before the risk exponent, one polynomial before
the instance, and one time bound before the independent tape. -/
def NearLinear : Prop :=
  ∃ (PC : Type) (_ : Fintype PC) (m : ProgramOn PC),
    ∀ a : ℕ, ∃ C d : ℕ, ∀ P : Input,
      let w := C*(Pack.labelBits P+1)^d
      let t := (P.m+1)*w
      tapeLength P a ≤ t ∧
      (∀ xs : List (Fin 2), xs.length = tapeLength P a →
        m.wordSize (funded P a xs) ≤ w ∧
        HaltsWithin m (tdWordRAM MachineKit.Portable.wordArithmetic) (funded P a xs) t ∧
        ∀ o, observed m P a t xs = some o → P.MaxFlowSolved o) ∧
      (Law.uniform (Fin 2)).probability (tapeLength P a)
        (fun xs => observed m P a t xs = none) ≤ 1 / ((P.m : ℚ)+1)^a

-- Sketch: A halted TD program retains its state. Move the
-- exact output witness to the common public time and decode.
theorem at_budget {call : Call} (m : ProgramOn PC)
    (hs : Solves m (tdWordRAM MachineKit.Portable.wordArithmetic)
      ⟨fun x y => y = output call x⟩)
    (P : Input) (a t : ℕ) (xs : List (Fin 2))
    (ht : ∃ i ≤ t, HaltsWithin m (tdWordRAM MachineKit.Portable.wordArithmetic)
      (funded P a xs) i) :
    HaltsWithin m (tdWordRAM MachineKit.Portable.wordArithmetic) (funded P a xs) t ∧
      observed m P a t xs = answer P call a (2^reserve P a) xs := by
  obtain ⟨y,hy,he⟩ := hs (funded P a xs)
  obtain ⟨i,hi,hstop⟩ := ht
  obtain ⟨s,h,hout⟩ := m.output_at_time _ hy hstop
  have h' := m.status_halted_mono _ h hi
  refine ⟨⟨s,h'⟩,?_⟩
  change y = output call (funded P a xs) at he
  unfold observed
  dsimp only
  rw [h']
  exact congrArg (Return.result P) (hout.trans he)

-- Sketch: Choose all constants before specializing to the
-- graph. Transfer the law pointwise on exactly the sampled tapes.
theorem Certified.nearLinear {call : Call} (h : Certified call) : NearLinear := by
  obtain ⟨K,pc,inst,m,scale,_,hs,law⟩ := h
  refine ⟨pc,inst,m,fun a => ?_⟩
  obtain ⟨A,b,C,d,E,f,hp⟩ := law a
  obtain ⟨L,j,hl⟩ := common_factor K A b C d E f m.width scale
  refine ⟨L,j,fun P => ?_⟩
  obtain ⟨ht,hw,hu⟩ := hl P
  obtain ⟨hlen,hm,hok,herr⟩ := hp P
  let t := (P.m+1)*(L*(Pack.labelBits P+1)^j)
  have he (xs : List (Fin 2)) (hx : xs.length = tapeLength P a) :=
    at_budget m hs P a t xs (by
      obtain ⟨i,hi,hhalt⟩ := (hm xs hx).2
      exact ⟨i,hi.trans hu,hhalt⟩)
  refine ⟨hlen.trans ht,fun xs hx => ⟨(hm xs hx).1.trans hw,(he xs hx).1,?_⟩,?_⟩
  · intro o ho
    exact hok xs o ((he xs hx).2.symm.trans ho)
  · refine le_trans ?_ herr
    apply Law.probability_mono
    intro xs hx ho
    exact (he xs hx).2.symm.trans ho

end BlockFlow.MaxFlow.WordFlow
