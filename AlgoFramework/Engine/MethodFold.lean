import Engine.Provider
import Engine.Contract

/-! A right fold whose element calculation precedes the recursive call and
whose combination follows it. This is a source-level operation over an
arbitrary service. With a stateless provider, its result is an ordinary right
fold of closed element and combination methods. -/

namespace Engine

namespace Method

variable {Q A B C : Type} {R : Q → Type}

/-- Calculate each element in traversal order, then combine the answers
from right to left. The order of service requests is observable to clients
of a stateful provider. -/
def foldMaprM (element : A → Method R B) (combine : B → C → Method R C)
    (seed : Method R C) : List A → Method R C
  | [] => seed
  | a :: rest => do
    let b ← element a
    let s ← foldMaprM element combine seed rest
    combine b s

/-- Linking a fold substitutes the provider at every request, including
requests in the initial value and the dependent combination. -/
theorem foldMaprM_link {J : Type} {T : J → Type} (impl : Reduction R T)
    (element : A → Method R B) (combine : B → C → Method R C)
    (seed : Method R C) (xs : List A) :
    (foldMaprM element combine seed xs).link impl =
      foldMaprM (fun a => (element a).link impl)
        (fun b s => (combine b s).link impl) (seed.link impl) xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [foldMaprM, link_bind, ih]

end Method

namespace Provider

variable {Q A B C : Type} {R : Q → Type}

/-- If the provider's state has type `Unit`, successive requests can be
closed separately without changing the result. -/
theorem unit_execute_bind (d : Provider R Unit) (p : Method R A)
    (f : A → Method R B) :
    (d.execute (p >>= f)).value = (d.execute (f (d.execute p).value)).value := by
  change (d.run (p >>= f) ()).value.1 = (d.run (f (d.run p ()).value.1) ()).value.1
  rw [run_bind]
  rfl

/-- Provider closure of a right fold for every unit-state provider. This
also applies after the normalizer has unfolded the provider constructor. -/
theorem unit_execute_foldMaprM (d : Provider R Unit)
    (element : A → Method R B) (combine : B → C → Method R C)
    (seed : Method R C) (xs : List A) :
    (d.execute (Method.foldMaprM element combine seed xs)).value =
      xs.foldr (fun a s => (d.execute (combine (d.execute (element a)).value s)).value)
        (d.execute seed).value := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [Method.foldMaprM, unit_execute_bind, List.foldr_cons, ih]

/-- A stateless provider preserves the result of sequencing even when each
part is evaluated in isolation. Unlike the result, the total work must add
both parts' charges. -/
theorem stateless_execute_bind (serve : ∀ q, Plan (R q))
    (p : Method R A) (f : A → Method R B) :
    ((stateless serve).execute (p >>= f)).value =
      ((stateless serve).execute (f ((stateless serve).execute p).value)).value :=
  unit_execute_bind (stateless serve) p f

/-- Stateless service evaluation of a right fold can proceed backwards in
one pass. The two per-element computations and the seed are still present
in the resulting function, so the machine compiler must realize them. -/
theorem execute_foldMaprM (serve : ∀ q, Plan (R q))
    (element : A → Method R B) (combine : B → C → Method R C)
    (seed : Method R C) (xs : List A) :
    ((stateless serve).execute (Method.foldMaprM element combine seed xs)).value =
      xs.foldr (fun a s => ((stateless serve).execute
        (combine ((stateless serve).execute (element a)).value s)).value)
        ((stateless serve).execute seed).value :=
  unit_execute_foldMaprM (stateless serve) element combine seed xs

end Provider
end Engine
