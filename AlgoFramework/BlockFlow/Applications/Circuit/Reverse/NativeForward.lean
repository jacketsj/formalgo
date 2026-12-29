import BlockFlow.Applications.Circuit.Reverse.Forward
import Engine.NativeRealProgram.Basic

/-! Lower a shared circuit's forward traversal to native scalar register
instructions. Input coordinates and the one-register-per-gate table
occupy caller-chosen disjoint addresses. Each gate contributes one
record, independently of how often later gates reference it.
-/

namespace BlockFlow.Applications.Circuit.Reverse.Native
open Engine.NativeReal.RegisterProgram

variable {J n N : Nat}

def gateStep (g : Gate J n) (inputs : Fin J → Fin N) (prev : Fin n → Fin N)
    (out : Fin N) : Step N :=
  match g with
  | .input j => .move out (inputs j)
  | .constant a _ => .literal out a
  | .add i j => .binary out .add (prev i) (prev j)
  | .mul i j => .binary out .mul (prev i) (prev j)
  | .div i j => .binary out .div (prev i) (prev j)

theorem gateStep_target (g : Gate J n) (inputs : Fin J → Fin N)
    (prev : Fin n → Fin N) (out : Fin N) :
    (gateStep g inputs prev out).target = out := by
  cases g <;> rfl

theorem gateStep_value (g : Gate J n) (inputs : Fin J → Fin N)
    (prev : Fin n → Fin N) (out : Fin N) (v : Fin N → ℝ)
    (x : Fin J → ℝ) (values : Vector ℝ n)
    (hx : ∀ j, v (inputs j) = x j)
    (hv : ∀ i : Fin n, v (prev i) = values[i.val]) :
    (gateStep g inputs prev out).value v = g.eval x values := by
  cases g <;> simp [gateStep,Step.value,Gate.eval,Engine.NativeReal.evalOp,hx,hv]

/-- Accumulate records by traversing the snoc representation once,
prepending each new instruction to the already accumulated tail. -/
def forwardInto (inputs : Fin J → Fin N) :
    {n : Nat} → DAG J n → (Fin n → Fin N) → Program N → Program N
  | _, .empty, _, tail => tail
  | _, .snoc (n := n) earlier g, values, tail =>
    forwardInto inputs earlier (values ∘ Fin.castSucc)
      (gateStep g inputs (values ∘ Fin.castSucc) (values (Fin.last n)) :: tail)

def forwardProgram (d : DAG J n) (inputs : Fin J → Fin N)
    (values : Fin n → Fin N) : Program N :=
  forwardInto inputs d values []

theorem forwardInto_append (d : DAG J n) (inputs : Fin J → Fin N)
    (values : Fin n → Fin N) (tail : Program N) :
    forwardInto inputs d values tail = forwardProgram d inputs values ++ tail := by
  induction d generalizing tail with
  | empty => rfl
  | @snoc n d g ih =>
    unfold forwardProgram
    simp only [forwardInto]
    rw [ih, ih (tail := [gateStep g inputs (values ∘ Fin.castSucc) (values (Fin.last n))])]
    simp

theorem forward_snoc (d : DAG J n) (g : Gate J n) (inputs : Fin J → Fin N)
    (values : Fin (n+1) → Fin N) :
    forwardProgram (d.snoc g) inputs values =
      forwardProgram d inputs (values ∘ Fin.castSucc) ++
        [gateStep g inputs (values ∘ Fin.castSucc) (values (Fin.last n))] :=
  forwardInto_append d inputs _ _

theorem forward_length (d : DAG J n) (inputs : Fin J → Fin N) (values : Fin n → Fin N) :
    (forwardProgram d inputs values).length = n := by
  induction d with
  | empty => rfl
  | @snoc n d g ih => simp [forward_snoc,ih]

-- Sketch: After the prefix, its table entries and all input
-- coordinates are available. The last instruction writes a fresh
-- table cell, preserving every earlier entry and all other storage.
theorem forward_exact (d : DAG J n) (inputs : Fin J → Fin N)
    (values : Fin n → Fin N) (v : Fin N → ℝ) (x : Fin J → ℝ)
    (hx : ∀ j, v (inputs j) = x j)
    (hd : ∀ j i, inputs j ≠ values i)
    (hi : Function.Injective values) :
    let u := run (forwardProgram d inputs values) v
    (∀ i : Fin n, u (values i) = (d.values x)[i.val]) ∧
      (∀ a, (∀ i, a ≠ values i) → u a = v a) := by
  induction d generalizing v with
  | empty =>
    exact ⟨fun i => i.elim0,fun _ _ => rfl⟩
  | @snoc n d g ih =>
    let prev := values ∘ Fin.castSucc
    let out := values (Fin.last n)
    let u := run (forwardProgram d inputs prev) v
    obtain ⟨hp,hf⟩ := ih prev v hx (fun j i => hd j i.castSucc)
      (fun i j h => Fin.castSucc_injective n (hi h))
    have hx' : ∀ j, u (inputs j) = x j :=
      fun j => (hf _ (fun i => hd j i.castSucc)).trans (hx j)
    have hval := gateStep_value g inputs prev out u x (d.values x) hx' hp
    rw [forward_snoc,run_append]
    change (∀ i : Fin (n+1), (gateStep g inputs prev out).run u (values i) =
      ((d.snoc g).values x)[i.val]) ∧
      (∀ a, (∀ i, a ≠ values i) → (gateStep g inputs prev out).run u a = v a)
    simp only [Step.run,gateStep_target,hval]
    refine ⟨?_,?_⟩
    · intro i
      by_cases h : i.val < n
      · let k : Fin n := ⟨i.val,h⟩
        have hk : k.castSucc = i := Fin.ext rfl
        have hn : values i ≠ out := by
          intro he
          have e := hi he
          have ev := congrArg Fin.val e
          simp [Fin.val_last] at ev
          omega
        rw [Function.update_of_ne hn,← hk]
        exact (hp k).trans (DAG.values_prior d g x k).symm
      · have he : i = Fin.last n := Fin.ext (by simp; omega)
        subst i
        simp [out]
    · intro a ha
      rw [Function.update_of_ne (ha (Fin.last n))]
      exact hf a (fun i => ha i.castSucc)

end BlockFlow.Applications.Circuit.Reverse.Native
