import Engine.MethodListFold
import Engine.MethodLoopCompiler

/-! Register the standard monadic-fold and linking laws independently of
any particular service interface. -/

attribute [method_rewrite] Engine.Method.foldMaprM_link Engine.Method.iterateM_link
  Engine.Method.foldlM_link Engine.Method.foldrM_link
  Engine.Provider.unit_execute_foldlM Engine.Provider.run_foldlM
  Engine.Provider.unit_execute_foldrM Engine.Provider.run_foldrM

namespace Engine.Method

/-- A branch can choose either method after linking. This law lets a
normalized traversal retain the guard and close the two selected branches
independently. -/
@[method_rewrite] theorem link_ite {Q J A : Type} {R : Q → Type} {T : J → Type}
    (impl : Reduction R T) (c : Prop) [Decidable c] (yes no : Method R A) :
    (if c then yes else no).link impl = if c then yes.link impl else no.link impl := by
  split <;> rfl

end Engine.Method
