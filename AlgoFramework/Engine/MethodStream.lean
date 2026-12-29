import Engine.Exposure
import Engine.Contract
import Engine.Stage
import Engine.Provider
import Engine.Keyed

/-! Lower relational open methods to streams with private provider state. -/
namespace Engine.Method

variable {Q J S : Type} {R : Q → Type} {T : J → Type}
variable {p : Nat → Nat → Method R Nat} {P : Nat → Nat → Nat → Prop}

/-- Initialize the provider on the first request and retain its state thereafter. -/
def handler (p : Nat → Nat → Method R Nat) (d : Provider R S) : Transition (Nat × S) :=
  fun i x state =>
    let result := (d.run (p i x) (if state.1 = 0 then d.setup.value else state.2)).value
    (result.1, (1, result.2))

theorem SolvesStream.handler_correct (h : SolvesStream p P) (d : Provider R S)
    (i x : Nat) (state : Nat × S) : P i x (handler p d i x state).1 :=
  d.run_correct (h i x) _

def streamGoal (P : Nat → Nat → Nat → Prop) (w : Nat) :
    Formalgo.IOSpec MachineKit.Input (List Nat) :=
  ⟨fun input ys => List.Forall₂
    (fun req y => if input.1 < w then y = 0 else P req.1 req.2 y) input.2 ys⟩

def keyedGoal (P : Nat → Nat → Nat → Prop) (w : Nat) :
    Formalgo.IOSpec MachineKit.Input (List Nat) :=
  ⟨fun input ys => List.Forall₂
    (fun req y => if keyedAddress w input.1 req.1 then P (req.1 / w) req.2 y else y = 0)
    input.2 ys⟩

def perKeyGoal (P : Nat → Nat → Nat → Prop) : Formalgo.IOSpec MachineKit.Input (List Nat) :=
  ⟨fun input ys => List.Forall₂
    (fun req y => if req.1 < input.1 then P req.1 req.2 y else y = 0) input.2 ys⟩

private theorem outputs_forall₂ {A : Type} (step : Access.Method A)
    (n : Nat) (post : (Nat × Nat) → Nat → Prop)
    (localStep : ∀ i x a, post (i, x) (step n i x a).1)
    (requests : MachineKit.Requests) (a : A) :
    List.Forall₂ post requests (Access.outputs step n a requests) := by
  induction requests generalizing a with
  | nil => exact .nil
  | cons req requests ih =>
    obtain ⟨i, x⟩ := req
    exact .cons (localStep i x a) (ih _)

theorem SolvesStream.refines [Fields S] (h : SolvesStream p P) (d : Provider R S) :
    MachineKit.Refines (stream (exposeCode (handler p d))) (streamGoal P (Fields.width (S := Nat × S))) := by
  intro input ys hy
  change ys = Access.outputs (fun _ => streamStep (handler p d)) input.1
    (input.1, Fields.zero) input.2 at hy
  subst ys
  unfold streamGoal
  dsimp only
  generalize input.2 = requests
  generalize (Fields.zero : Nat × S) = state
  induction requests generalizing state with
  | nil => exact .nil
  | cons req requests ih =>
    obtain ⟨i, x⟩ := req
    by_cases small : input.1 < Fields.width (S := Nat × S)
    · simp only [Access.outputs, streamStep, if_pos small]
      exact .cons rfl (by simpa only [if_pos small] using ih state)
    · simp only [Access.outputs, streamStep, if_neg small]
      exact .cons (h.handler_correct d i x state)
        (by simpa only [if_neg small] using ih (handler p d i x state).2)

theorem SolvesStream.keyedRefines [Fields S] (h : SolvesStream p P) (d : Provider R S) :
    MachineKit.Refines (keyedPack (handler p d)).spec
      (keyedGoal P (Fields.width (S := Nat × S))) := by
  intro input ys hy
  have model := (Stage.direct (handler p d)).keyedRefines input ys hy
  let w := Fields.width (S := Nat × S)
  let step : Access.Method (Nat → (Nat × S)) := fun n i x rows =>
    if keyedAddress w n i then
      let result := handler p d (i / w) x (rows (i / w))
      (result.1, fun j => if j = i / w then result.2 else rows j)
    else (0, rows)
  let keyedStep : Transition (Nat × (Nat → Nat × S)) := fun i x (n, rows) =>
    let result := step n i x rows
    (result.1, (n, result.2))
  have trace (requests : MachineKit.Requests) (rows : Nat → Nat × S) :
      Access.outputs (fun _ => keyedStep)
        input.1 (input.1, rows) requests = Access.outputs step input.1 rows requests := by
    induction requests generalizing rows with
    | nil => rfl
    | cons req requests ih =>
      obtain ⟨i, x⟩ := req
      change (step input.1 i x rows).1 ::
        Access.outputs (fun _ => keyedStep)
          input.1 (input.1, (step input.1 i x rows).2) requests = _
      rw [ih]
      rfl
  change ys = Access.outputs (fun _ => keyedStep)
    input.1 (input.1, fun _ => Fields.zero) input.2 at model
  rw [trace] at model
  rw [model]
  unfold keyedGoal
  apply outputs_forall₂
  intro i x rows
  change (if keyedAddress w input.1 i then P (i / w) x (step input.1 i x rows).1
    else (step input.1 i x rows).1 = 0)
  by_cases valid : keyedAddress w input.1 i
  · simpa [step, valid] using h.handler_correct d (i / w) x (rows (i / w))
  · simp [step, valid]

/-- Encoding row keys preserves the relational goal, including out-of-bounds requests. -/
theorem keyedGoal_valid_iff (P : Nat → Nat → Nat → Prop) {w : Nat} (positive : 0 < w)
    (input : MachineKit.Input) (ys : List Nat) :
    (keyedGoal P w).valid (Stage.keyedInput w input) ys ↔ (perKeyGoal P).valid input ys := by
  obtain ⟨n, requests⟩ := input
  have small : w - 1 < w := by omega
  have valid (i : Nat) : keyedAddress w (n * w) (i * w + (w - 1)) ↔ i < n := by
    have rem : (i * w + (w - 1)) % w = w - 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]
    simp only [keyedAddress, rem, eq_self, positive, and_true]
    constructor
    · intro h
      by_contra! hn
      have bound := Nat.mul_le_mul_right w hn
      omega
    · intro h
      have bound := Nat.mul_le_mul_right w (show i + 1 ≤ n by omega)
      rw [Nat.add_mul, Nat.one_mul] at bound
      omega
  have quotient (i : Nat) : (i * w + (w - 1)) / w = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ positive, Nat.div_eq_of_lt small, Nat.zero_add]
  simp only [keyedGoal, perKeyGoal, Stage.keyedInput]
  induction requests generalizing ys with
  | nil => simp
  | cons req requests ih =>
    obtain ⟨i, x⟩ := req
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.map_cons, List.forall₂_cons, valid, quotient]
      exact and_congr_right fun _ => ih ys

end Engine.Method
