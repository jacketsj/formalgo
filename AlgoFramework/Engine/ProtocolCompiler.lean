import Engine.Protocol
import Engine.MethodCompiler

/-! A separately registered adapter for stateful protocols. It retains both
object state and provider state between requests. -/
namespace Engine.Object
open Formalgo
abbrev Request := Nat × Nat
variable {Q A B D : Type} {R : Q → Type} {p : Object R Request Nat A}
    {s : Protocol Request Nat B}

def run (p : Object R Request Nat A) (d : Provider R D) : Transition (Nat × A × D) :=
  fun i x state =>
    let a := if state.1 = 0 then p.initial else state.2.1
    let b := if state.1 = 0 then d.setup.value else state.2.2
    let r := (d.run (p.update (i,x) a) b).value
    (r.1.1, (1,r.1.2,r.2))

def spec (s : Protocol Request Nat B) (w : Nat) : IOSpec MachineKit.Input (List Nat) :=
  ⟨fun input ys => if input.1 < w then ys = input.2.map (fun _ => 0)
    else s.accepts input.2 ys⟩

private theorem trace (p : Object R Request Nat A) (d : Provider R D)
    [Fields A] [Fields D] (n : Nat) (requests : MachineKit.Requests)
    (state : Nat × A × D) :
    let ys := Access.outputs (fun _ => streamStep (p.run d)) n (n,state) requests
    if n < Fields.width (S := Nat × A × D) then ys = requests.map (fun _ => 0)
    else p.behavior.Trace (if state.1 = 0 then p.initial else state.2.1) requests ys := by
  induction requests generalizing state with
  | nil => split <;> first | rfl | exact .nil _
  | cons req xs ih =>
    obtain ⟨i,x⟩ := req
    by_cases small : n < Fields.width (S := Nat × A × D)
    · simpa only [Access.outputs,streamStep,if_pos small,List.map_cons,List.cons.injEq,
        true_and,eq_self] using ih state
    · simp only [Access.outputs,streamStep,if_neg small]
      refine .cons (b := (p.run d i x state).2.2.1) ?_ ?_
      · let a := if state.1 = 0 then p.initial else state.2.1
        let b := if state.1 = 0 then d.setup.value else state.2.2
        exact d.run_correct ((Method.ensures_iff (p.update (i,x) a) _).mpr fun _ h => h) b
      · specialize ih (p.run d i x state).2
        rw [if_neg small] at ih
        exact ih

attribute [method_source] Object

@[method_adapter] theorem Realizes.compile [Fields A] [Fields D]
    (h : p.Realizes s) (d : Provider R D) :
    MachineKit.Refines (stream (exposeCode (p.run d)))
      (spec s (Fields.width (S := Nat × A × D))) := by
  intro input ys hy
  change ys = Access.outputs (fun _ => streamStep (p.run d)) input.1
    (input.1,Fields.zero) input.2 at hy
  subst ys
  have result := trace p d input.1 input.2 Fields.zero
  unfold spec
  dsimp only
  by_cases small : input.1 < Fields.width (S := Nat × A × D)
  · simpa only [if_pos small] using result
  · simp only [if_neg small] at result ⊢
    exact Protocol.Refines.accepts h result

/-- The public time statement contains only the protocol on logical histories.
All physical inputs, including undersized ones, are handled by the compiled theorem. -/
def Linear (s : Protocol Request Nat B) : Prop :=
  ∃ (w : Nat) (ops : List WordRAM.Operation) (time : MachineKit.Input → Nat) (C : Nat),
    (tdWordRAM ops).SolvableWithin (spec s w) time ∧
    (∀ xs ys, (spec s w).valid (w,xs) ys ↔ s.accepts xs ys) ∧
    ∀ xs, time (w,xs) ≤ C * (xs.length + 1)

theorem linear {w : Nat} {ops : List WordRAM.Operation}
    (compiled : ∃ c : Nat, (tdWordRAM ops).SolvableWithin (spec s w)
      (fun p => c * MachineKit.length p)) : Linear s := by
  obtain ⟨c,run⟩ := compiled
  refine ⟨w,ops,_,c*(w+1),run,?_,?_⟩
  · simp [spec]
  · intro xs
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    simp only [MachineKit.length,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

end Engine.Object

macro "compile_object " n:ident " from " h:term " using " d:term : command =>
  `(compile_method $n from $h using $d
    stage_corollary $n using Engine.Object.linear)
