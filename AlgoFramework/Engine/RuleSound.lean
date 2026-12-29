import Engine.Rules
import Engine.AccessCompiler
import Engine.OfflineCompiler

namespace Engine
open Access Formalgo

def choose {α : Type} (n i x : ℕ) (vs : List ℕ) (yes no : α) : Value → α
  | .less a b => if a.eval n i x vs < b.eval n i x vs then yes else no
  | .equal a b => if a.eval n i x vs = b.eval n i x vs then yes else no
  | c => if c.eval n i x vs = 0 then no else yes

def evalTree (n i x : ℕ) (vs : List ℕ) (s : Cells) : Tree → ℕ × Cells
  | .finish y => (y.eval n i x vs, s)
  | .fetch k t => evalTree n i x (vs ++ [s.get (k.eval n i x vs)]) s t
  | .put k v t => evalTree n i x vs (s.set (k.eval n i x vs) (v.eval n i x vs)) t
  | .branch c t e => choose n i x vs (evalTree n i x vs s t) (evalTree n i x vs s e) c

def interpret (t : Tree) (i x : ℕ) (s : Cells) : ℕ × Cells := evalTree s.size i x [] s t

private theorem choose_eq {α : Type} (c : Value) (n i x : ℕ) (vs : List ℕ) (yes no : α) :
    choose n i x vs yes no c = if c.eval n i x vs = 0 then no else yes := by
  cases c <;> simp [choose, Value.eval]
  split <;> split <;> first | rfl | omega

private theorem ofArray_set (a : Array ℕ) (i x : ℕ) :
    Cells.ofArray (a.setIfInBounds i x) = (Cells.ofArray a).set i x := by
  unfold Cells.ofArray Cells.set
  congr 1
  · simp
  · funext j
    exact cell_write a i x j

private theorem evalTree_correct (t : Tree) (n i x : ℕ) (vs : List ℕ) (a : Array ℕ) :
    let r := (t.denote n i x vs).run a
    (r.1, Cells.ofArray r.2) = evalTree n i x vs (Cells.ofArray a) t := by
  induction t generalizing vs a with
  | finish y => rfl
  | fetch k t ih => exact ih _ _
  | put k v t ih =>
    simp only [Tree.denote, write_bind, evalTree, ← ofArray_set]
    exact ih _ _
  | branch c t e ht he =>
    simp only [Tree.denote, Value.select_eq, evalTree, choose_eq]
    split
    · exact he _ _
    · exact ht _ _

private theorem denote_size (t : Tree) (n i x : ℕ) (vs : List ℕ) (a : Array ℕ) :
    ((t.denote n i x vs).run a).2.size = a.size := by
  induction t generalizing vs a with
  | finish y => rfl
  | fetch k t ih => exact ih _ _
  | put k v t ih => rw [Tree.denote, write_bind, ih, Array.size_setIfInBounds]
  | branch c t e ht he =>
    simp only [Tree.denote, Value.select_eq]
    split
    · exact he _ _
    · exact ht _ _

theorem ruleRefines (t : Tree) :
    MachineKit.Refines (Access.spec t.request) (Rule.spec (interpret t)) := by
  apply simulate (fun n a s => a.size = n ∧ Cells.ofArray a = s)
  · intro n
    refine ⟨by simp, ?_⟩
    unfold Cells.ofArray Cells.empty
    simp only [Array.size_replicate]
    congr 1
    funext i
    exact cell_empty n i
  · intro n i x a s hs
    obtain ⟨hn, rfl⟩ := hs
    have hr := evalTree_correct t n i x [] a
    have hs : (Cells.ofArray a).size = n := hn
    simp only [interpret, hs]
    exact ⟨congrArg Prod.fst hr, (denote_size t n i x [] a).trans hn, congrArg Prod.snd hr⟩

theorem ruleCompiled (f : Rule) (t : Tree) (h : interpret t = f) :
    ∃ C : ℕ, (tdWordRAM (operations (driver (t.emit 0)))).SolvableWithin (Rule.spec f)
      (fun p => C * MachineKit.length p) := by
  subst f
  machine_transfer t.linear
  exact ruleRefines t

private theorem walk_correct (t : Tree) (n fuel i : ℕ) (a : Array ℕ) (hn : a.size = n) :
    let r := (walk t.request n 0 fuel i).run a
    (r.1, Cells.ofArray r.2) =
      Sweep.run (fun i s => interpret t i 0 s) fuel i (Cells.ofArray a) := by
  induction fuel generalizing i a with
  | zero => rfl
  | succ fuel ih =>
    by_cases hi : i = 0
    · subst i
      rw [walk_run_zero_cursor]
      simp [Sweep.run]
    · rw [walk_run_succ _ _ _ _ _ _ hi, Sweep.run, if_neg hi]
      have hr := evalTree_correct t n i 0 [] a
      change (((t.request n i 0).run a).1, Cells.ofArray ((t.request n i 0).run a).2) =
        evalTree n i 0 [] (Cells.ofArray a) t at hr
      have hs : (Cells.ofArray a).size = n := hn
      simp only [interpret, hs, ← hr]
      exact ih _ _ ((denote_size t n i 0 [] a).trans hn)

theorem sweepRefines (t : Tree) :
    MachineKit.Refines (Offline.spec t.request) (Sweep.spec (fun i s => interpret t i 0 s)) := by
  apply Offline.verify
  intro d
  have hn : d.initial.size = d.capacity := d.initial_size
  have h := congrArg Prod.snd (walk_correct t d.capacity d.capacity d.cursor d.initial hn)
  change d.result t.request = d.output.map
    (Sweep.result (fun i s => interpret t i 0 s) d.cursor (Cells.ofArray d.initial)).get
  have hs : (Cells.ofArray d.initial).size = d.capacity := hn
  unfold Sweep.result
  rw [hs, ← h]
  rfl

theorem sweepCompiled (f : Sweep) (b t e : Tree) (hb : b.request = Offline.beginRequest)
    (ht : (fun i s => interpret t i 0 s) = f) (he : e.request = Offline.endRequest) :
    ∃ C : ℕ, (tdWordRAM (operations (driver (Traversal.code b t e)))).SolvableWithin
      (Sweep.spec f) (fun q => C * MachineKit.length q) := by
  subst f
  machine_transfer Offline.compiled t.request b t e hb rfl he
  exact sweepRefines t

end Engine
