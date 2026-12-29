import Engine.RationalReplayPack

/-! Materialize the represented values of a guarded rational row table
and reduce its success flags. Both passes are explicitly charged;
no opaque map or fold appears in a preparation expression. -/

namespace Engine.RationalWords.AccTable
open Engine MachineKit.Control

abbrev Input := List IndexFold.Acc
abbrev Output := Nat × List Words

def output (xs : Input) : Output := (ReplayPack.flag xs,xs.map Prod.snd)

def extractPlan : Algorithm (fun xs : Input => (xs,xs.map Prod.snd)) :=
  (Algorithm.fillRows List.length (fun xs i => (Coordinates.read xs i).2)).congr
    (fun xs => by
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi hj
        have hlt : i < xs.length := by simpa using hj
        simp [Coordinates.read,hlt])

def plan : Algorithm output :=
  extractPlan.thenDo ((Algorithm.fold (fun a (row : IndexFold.Acc) => min a row.1) 1).first (List Words))

def work (xs : Input) : Nat := 4*xs.length+7

theorem plan_cost (xs : Input) : plan.cost xs ≤ work xs := by
  change (xs.length+1+(2*xs.length+3))+(1+(xs.length+1+1))≤_
  unfold work
  omega

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct.bound plan_cost

instance : Growth work := by unfold work; infer_instance

noncomputable def tree : InvariantProgram plan.kernel := .infer _
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

theorem flag_ofFn {n : Nat} (f : Fin n → Words) :
    ReplayPack.flag (List.ofFn (fun i => (1,f i))) = 1 := by
  have aux (xs : Input) (h : ∀ p ∈ xs, p.1 = 1) :
      ReplayPack.flag xs = 1 := by
    unfold ReplayPack.flag
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldl_cons,h p (by simp),min_self]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
  apply aux
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  rfl

theorem output_ofFn {n : Nat} (f : Fin n → Words) :
    output (List.ofFn (fun i => (1,f i))) = (1,List.ofFn f) := by
  simp [output,flag_ofFn,List.map_ofFn,Function.comp_def]

end Engine.RationalWords.AccTable
