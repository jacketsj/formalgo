import Engine.Ranked
import Engine.TreeDecision
import Engine.Charged
import Engine.ServiceSize

/-! Mathematical procedures can use ordinary monadic notation to combine
values and their charges. A service performs such procedures over its
logical state and inherits the stream theorem for priced responses. -/

namespace Engine

namespace Charged

variable {A B : Type}

instance : Monad Charged where
  pure := free
  bind := thenDo
  map := map

instance : LawfulMonad Charged := by
  apply LawfulMonad.mk'
  · intro α x
    exact map_id x
  · intro α β x f
    exact free_thenDo x f
  · intro α β γ x f g
    exact thenDo_assoc x f g
  · intro α β x y
    change map (Function.const β x) y = map (Function.const β x) y
    rfl
  · intro α β x y
    cases x
    cases y
    simp [SeqLeft.seqLeft, Bind.bind, Pure.pure, thenDo, free]
  · intro α β x y
    rfl
  · intro α β f x
    cases x
    rfl
  · intro α β f x
    rfl

@[simp] theorem pure_value (a : A) : (pure a : Charged A).value = a := rfl
@[simp] theorem pure_cost (a : A) : (pure a : Charged A).cost = 0 := rfl

@[simp] theorem bind_value (c : Charged A) (f : A → Charged B) :
    (c >>= f).value = (f c.value).value := rfl

@[simp] theorem bind_cost (c : Charged A) (f : A → Charged B) :
    (c >>= f).cost = c.cost + (f c.value).cost := rfl

@[simp] theorem fmap_value (f : A → B) (c : Charged A) :
    (f <$> c).value = f c.value := rfl

@[simp] theorem fmap_cost (f : A → B) (c : Charged A) : (f <$> c).cost = c.cost := rfl

end Charged

namespace Ranked

variable {A F B : Type} [Inhabited B]

/-- Charge a ranked recursive call by its rank. -/
def call (q : Ranked A F B) (a : A) : Charged B := .pay (q.rank a) (q.eval a)

@[simp] theorem call_value (q : Ranked A F B) (a : A) : (q.call a).value = q.eval a := rfl
@[simp] theorem call_cost (q : Ranked A F B) (a : A) : (q.call a).cost = q.rank a := rfl

end Ranked

namespace TreeRecursion

variable {α P F Y : Type}

/-- Charge a single-path tree recursion by the height of its input. -/
def call (q : TreeRecursion α P F Y) (p : P) (t : BinaryTree α) : Charged Y :=
  .pay t.height (q.eval p t)

@[simp] theorem call_value (q : TreeRecursion α P F Y) (p : P) (t : BinaryTree α) :
    (q.call p t).value = q.eval p t := rfl

@[simp] theorem call_cost (q : TreeRecursion α P F Y) (p : P) (t : BinaryTree α) :
    (q.call p t).cost = t.height := rfl

end TreeRecursion

variable {S I O M : Type}

/-- Serve a sequence of mathematical procedures using any device realizing
their updates and prices. -/
def perform (start : S) (op : I → S → Charged (S × O)) :=
  respond start (fun i s => (op i s).value) (fun i s => (op i s).cost)

namespace perform

/-- The sum of the charges on the logical state trajectory. -/
abbrev work (start : S) (op : I → S → Charged (S × O)) :=
  respond.work start (fun i s => (op i s).value) (fun i s => (op i s).cost)

@[simp] theorem work_nil (start : S) (op : I → S → Charged (S × O)) :
    work start op [] = 0 := rfl

theorem work_cons (start : S) (op : I → S → Charged (S × O)) (i : I) (xs : List I) :
    work start op (i :: xs) = (op i start).cost + 1 + work (op i start).value.1 op xs := rfl

/-- Every realizing device gives the same sequence of replies. -/
theorem correct (start : S) (op : I → S → Charged (S × O)) :
    (perform start op).RunsIn
      (fun xs ys => ys = (Kernel.scanResult (fun s i => (op i s).value) xs start).1)
      (work start op) :=
  respond.correct start (fun i s => (op i s).value) (fun i s => (op i s).cost)

variable {initial : S} {op : I → S → Charged (S × O)} {spec : Protocol I O M}

/-- A local state interpretation establishes the protocol for all clients. -/
theorem realizes (view : S → M) (inv : S → Prop)
    (init : inv initial ∧ view initial = spec.initial)
    (move : ∀ i s, inv s → let t := (op i s).value; inv t.1 ∧
      spec.step i (view s) t.2 (view t.1)) :
    (perform initial op).RunsIn spec.accepts (work initial op) :=
  respond.realizes view inv init move

/-- For deterministic protocols, prove the local update commutation law. -/
theorem action {start : M} {update : M × I → M × O} (view : S → M) (inv : S → Prop)
    (init : inv initial ∧ view initial = start)
    (move : ∀ i s, inv s → let t := (op i s).value; inv t.1 ∧
      (view t.1, t.2) = update (view s, i)) :
    (perform initial op).RunsIn (Protocol.action start update).accepts (work initial op) :=
  respond.action view inv init move

/-- A local bound on charges and size increase yields a polynomial
work envelope in the length of the request stream. -/
theorem controlled (size : S → Nat) (increase : Nat) (inv : S → Prop)
    (init : inv initial)
    (move : ∀ i s, inv s → inv (op i s).value.1 ∧ (op i s).cost ≤ size s ∧
      size (op i s).value.1 ≤ size s + increase) :
    PolynomialIn List.length (work initial op) :=
  respond.controlled size increase inv init move

end perform

end Engine
