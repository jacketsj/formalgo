import Engine.Grouping

/-! A client of an optimization stage needs only lookup and its meaning. -/
namespace Engine
variable {K J V : Type} {R T : K → V → Prop} {score : V → Nat}

structure Answer (R : K → V → Prop) (score : V → Nat) where
  get : K → Option V
  correct : Optimum R (fun x y => score x ≤ score y) get

namespace Answer
def group (a : Answer R score) (members : J → List K) :
    Answer (fun j v => ∃ k ∈ members j, R k v) score :=
  ⟨Optimum.group score members a.get,a.correct.grouped members⟩

def congr (a : Answer R score) (eq : ∀ k v, R k v ↔ T k v) : Answer T score :=
  ⟨a.get,a.correct.congr eq⟩

theorem absent (a : Answer R score) (k : K) :
    a.get k = none ↔ ¬ ∃ v, R k v :=
  a.correct.absent k

theorem found (a : Answer R score) {k v} (e : a.get k = some v) :
    R k v ∧ ∀ w, R k w → score v ≤ score w :=
  a.correct.found e

theorem agree {U : K → Nat → Prop} (a b : Answer U id) : a.get = b.get :=
  Optimum.unique a.correct b.correct (fun _ _ x y => Nat.le_antisymm x y)
end Answer
end Engine
