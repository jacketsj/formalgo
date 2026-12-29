import Engine.AccessTree
import Engine.AccessModel

namespace Engine.Access.View

abbrev Store := ℕ → ℕ
abbrev Request := ℕ → ℕ → ℕ → StateM Store ℕ

def read (n i : ℕ) : StateM Store ℕ := fun s => ((if i < n then s i else 0), s)

def write (n i x : ℕ) : StateM Store Unit :=
  fun s => ((), fun j => if i < n ∧ j = i then x else s j)

def spec (f : Request) := Access.model (fun _ _ => 0) (fun n i x => (f n i x).run)

private def select (n i x : ℕ) (vs : List ℕ)
    (yes no : StateM Store ℕ) : Value → StateM Store ℕ
  | .less a b => if a.eval n i x vs < b.eval n i x vs then yes else no
  | .equal a b => if a.eval n i x vs = b.eval n i x vs then yes else no
  | c => if c.eval n i x vs = 0 then no else yes

private theorem select_eq (c : Value) (n i x : ℕ) (vs : List ℕ)
    (yes no : StateM Store ℕ) :
    select n i x vs yes no c = if c.eval n i x vs = 0 then no else yes := by
  cases c <;> simp [select, Value.eval]
  split <;> split <;> first | rfl | omega

private def denote (n i x : ℕ) (vs : List ℕ) : Tree → StateM Store ℕ
  | .finish y => pure (y.eval n i x vs)
  | .fetch k t => do
    let v ← read n (k.eval n i x vs)
    denote n i x (vs ++ [v]) t
  | .put k v t => do
    write n (k.eval n i x vs) (v.eval n i x vs)
    denote n i x vs t
  | .branch c t e => select n i x vs (denote n i x vs t) (denote n i x vs e) c

def request (t : Tree) : Request := fun n i x => denote n i x [] t

private def Represents (n : ℕ) (a : Array ℕ) (s : Store) : Prop :=
  ∃ h : a.size = n, ∀ j (hj : j < n), a[j]'(h ▸ hj) = s j

private theorem read_eq {n : ℕ} {a : Array ℕ} {s : Store} (h : Represents n a s) (k : ℕ) :
    ((Access.read k).run a).1 = ((read n k).run s).1 := by
  obtain ⟨sz, cells⟩ := h
  change a[k]?.getD 0 = if k < n then s k else 0
  by_cases hk : k < n
  · have ha : k < a.size := by omega
    simp [ha, hk, cells k hk]
  · have ha : ¬ k < a.size := by omega
    simp [ha, hk]

private theorem write_rep {n : ℕ} {a : Array ℕ} {s : Store} (h : Represents n a s) (k v : ℕ) :
    Represents n ((Access.write k v).run a).2 ((write n k v).run s).2 := by
  obtain ⟨sz, cells⟩ := h
  change Represents n (a.setIfInBounds k v) (fun j => if k < n ∧ j = k then v else s j)
  refine ⟨by simp [sz], ?_⟩
  intro j hj
  by_cases he : j = k
  · subst j
    simp [hj]
  · rw [Array.getElem_setIfInBounds_ne (show j < a.size by omega) (Ne.symm he)]
    simp [he, cells j hj]

private theorem step (t : Tree) (n i x : ℕ) (vs : List ℕ) (a : Array ℕ) (s : Store)
    (h : Represents n a s) :
    ((t.denote n i x vs).run a).1 = ((denote n i x vs t).run s).1 ∧
    Represents n ((t.denote n i x vs).run a).2 ((denote n i x vs t).run s).2 := by
  induction t generalizing vs a s with
  | finish y => exact ⟨rfl, h⟩
  | fetch k t ih =>
    have hr := read_eq h (k.eval n i x vs)
    change (a[k.eval n i x vs]?.getD 0) = (if k.eval n i x vs < n then s (k.eval n i x vs) else 0) at hr
    unfold Tree.denote denote
    rw [StateT.run_bind, StateT.run_bind]
    dsimp only [Access.read, read, StateT.run]
    rw [hr]
    exact
      ih (vs ++ [if k.eval n i x vs < n then s (k.eval n i x vs) else 0]) a s h
  | put k v t ih =>
    exact ih vs _ _ (write_rep h (k.eval n i x vs) (v.eval n i x vs))
  | branch c yes no hy hn =>
    simp only [Tree.denote, denote, Value.select_eq, select_eq]
    split
    · exact hn vs a s h
    · exact hy vs a s h

theorem refines (t : Tree) :
    MachineKit.Refines (Engine.Access.spec t.request) (spec (request t)) := by
  apply Access.simulate Represents
  · intro n
    exact ⟨by simp, by intros; simp⟩
  · intro n i x a s h
    exact step t n i x [] a s h

end Engine.Access.View
