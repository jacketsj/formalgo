import Engine.Dictionary

namespace Engine.Dictionary
variable {K Q V : Type} [DecidableEq K] [DecidableEq Q]

/-- Sparse product keys use one inner map for each outer key actually touched.
Either component can choose its own representation. -/
def nested (inner : Implementation Q V) (outer : Implementation K inner.State) :
    Implementation (K × Q) V where
  State := outer.State
  empty := outer.empty
  lookup s k := inner.lookup ((outer.lookup s k.1).getD inner.empty) k.2
  update s k v := outer.update s k.1
    (inner.update ((outer.lookup s k.1).getD inner.empty) k.2 v)
  lookup_empty := by simp [outer.lookup_empty,inner.lookup_empty]
  lookup_update := by
    rintro s ⟨a,b⟩ v ⟨i,j⟩
    by_cases e : a = i
    · subst i
      simp [outer.lookup_update,inner.lookup_update]
    · simp [outer.lookup_update,e]

/-- A family of representations, polymorphic in the values to store. -/
class Storage (K : Type) [DecidableEq K] where
  make : (V : Type) → Implementation K V

instance (priority := low) [Ord K] [Std.TransCmp (compare (α := K))]
    [Std.LawfulEqCmp (compare (α := K))] : Storage K where
  make _ := treeMap compare

instance [Storage K] [Storage Q] : Storage (K × Q) where
  make V := nested (Storage.make (K := Q) V) (Storage.make (K := K) _)

def indexed [Storage K] : Implementation K V := Storage.make V

end Engine.Dictionary
