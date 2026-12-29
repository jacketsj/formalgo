import Trials.DFS
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Function.Basic

open CompilerLab
open scoped BigOperators

namespace CursorDFS

variable {V : Type} [DecidableEq V] [Fintype V]

structure CursorState (V : Type) where
  dfs : DFSTrial.State V
  rest : V → List V

def initial (adj : V → List V) (r : V) : CursorState V :=
  ⟨DFSTrial.Initial r, adj⟩

def active (s : CursorState V) : Bool := DFSTrial.active s.dfs

/-- Each probe consumes one list cell. A suspended frame resumes with its
remaining list, even when the graph contains repeated adjacency entries. -/
def step (s : CursorState V) : Job (CursorState V) :=
  match s.dfs.stack with
  | [] => ⟨s, 0⟩
  | u :: tail =>
    match s.rest u with
    | [] => ⟨{s with dfs := {s.dfs with stack := tail}}, 0⟩
    | v :: vs =>
      let rest := Function.update s.rest u vs
      if v ∈ s.dfs.unseen then
        ⟨⟨DFSTrial.push s.dfs v, rest⟩, 1⟩
      else ⟨{s with rest := rest}, 1⟩

def remaining (rest : V → List V) : ℕ := ∑ x, (rest x).length

def rank (s : CursorState V) : ℕ := DFSTrial.rank s.dfs + remaining s.rest

def credit (s : CursorState V) : ℕ := DFSTrial.rank s.dfs + 2 * remaining s.rest

def Good (adj : V → List V) (r : V) (s : CursorState V) : Prop :=
  DFSTrial.Invariant adj r s.dfs ∧
    ∀ x, ∃ done, adj x = done ++ s.rest x ∧ ∀ v ∈ done, v ∉ s.dfs.unseen

theorem initial_good (adj : V → List V) (r : V) : Good adj r (initial adj r) :=
  ⟨DFSTrial.initial_inv adj r, fun _ => ⟨[], rfl, by simp⟩⟩

omit [Fintype V] in
private theorem find_rest (s : CursorState V) (adj : V → List V) (r : V)
    (h : Good adj r s) (u : V) :
    (adj u).find? (fun v => decide (v ∈ s.dfs.unseen)) =
      (s.rest u).find? (fun v => decide (v ∈ s.dfs.unseen)) := by
  obtain ⟨done, hd, hseen⟩ := h.2 u
  rw [hd]
  clear hd h
  induction done with
  | nil => rfl
  | cons x xs ih =>
    have hx := hseen x (by simp)
    simp only [List.cons_append, List.find?_cons, hx, decide_false]
    exact ih (fun v hv => hseen v (List.mem_cons_of_mem _ hv))

omit [Fintype V] in
private theorem consume (s : CursorState V) (adj : V → List V) (r : V)
    (h : Good adj r s) {u v : V} {vs : List V} (hr : s.rest u = v :: vs)
    (t : DFSTrial.State V) (ht : DFSTrial.Invariant adj r t)
    (hsub : t.unseen ⊆ s.dfs.unseen) (hv : v ∉ t.unseen) :
    Good adj r ⟨t, Function.update s.rest u vs⟩ := by
  refine ⟨ht, ?_⟩
  intro x
  obtain ⟨done, hd, hseen⟩ := h.2 x
  by_cases hx : x = u
  · subst x
    refine ⟨done ++ [v], ?_, ?_⟩
    · simpa [List.append_assoc, hr] using hd
    · intro z hz hz'
      rcases List.mem_append.mp hz with hz | hz
      · exact hseen z hz (hsub hz')
      · simp at hz
        exact hv (hz ▸ hz')
  · exact ⟨done, by simpa [Function.update_of_ne hx] using hd,
      fun z hz hz' => hseen z hz (hsub hz')⟩

private theorem remaining_consume (rest : V → List V) {u v : V} {vs : List V}
    (h : rest u = v :: vs) :
    remaining (Function.update rest u vs) + 1 = remaining rest := by
  unfold remaining
  have hmem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ _
  rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem]
  have heq : (∑ x ∈ Finset.univ.erase u, (Function.update rest u vs x).length) =
      ∑ x ∈ Finset.univ.erase u, (rest x).length := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [heq, Function.update_self, h]
  simp [Nat.add_assoc]

/-- Each probe is charged to exactly one consumed adjacency entry. -/
theorem step_probes (s : CursorState V) :
    remaining (step s).result.rest + (step s).work = remaining s.rest := by
  cases hs : s.dfs.stack with
  | nil => simp [step, hs]
  | cons u tail =>
    cases hr : s.rest u with
    | nil => simp [step, hs, hr]
    | cons v vs =>
      by_cases hv : v ∈ s.dfs.unseen
      · simpa [step, hs, hr, hv] using remaining_consume s.rest hr
      · simpa [step, hs, hr, hv] using remaining_consume s.rest hr

/-- A count of adjacency probes over the same cursor loop. -/
def probes : ℕ → CursorState V → ℕ
  | 0, _ => 0
  | fuel + 1, s => if active s then (step s).work + probes fuel (step s).result else 0

theorem loop_probes (fuel : ℕ) (s : CursorState V) :
    remaining (Job.loop active step fuel s).result.rest + probes fuel s =
      remaining s.rest := by
  induction fuel generalizing s with
  | zero => simp [Job.loop, probes]
  | succ fuel ih =>
    cases ha : active s with
    | false => simp [Job.loop, probes, ha]
    | true =>
      simp only [Job.loop, probes, ha, if_true, Job.thenDo]
      have h := ih (step s).result
      have hstep := step_probes s
      omega

theorem progress (adj : V → List V) (r : V)
    (symm : ∀ x y, y ∈ adj x → x ∈ adj y) (s : CursorState V)
    (h : Good adj r s) (ha : active s = true) :
    Good adj r (step s).result ∧ rank (step s).result < rank s ∧
    1 + (step s).work + credit (step s).result ≤ credit s ∧
    ((step s).result.dfs = s.dfs ∨ (step s).result.dfs = (DFSTrial.step adj s.dfs).result) := by
  have hmodel := DFSTrial.advance adj r symm s.dfs h.1 ha
  cases hs : s.dfs.stack with
  | nil => simp [active, DFSTrial.active, hs] at ha
  | cons u tail =>
    have hf := find_rest s adj r h u
    cases hr : s.rest u with
    | nil =>
      have he : (step s).result.dfs = (DFSTrial.step adj s.dfs).result := by
        simp [step, DFSTrial.step, hs, hr, hf]
      have hn := hmodel.2.1
      rw [← he] at hn
      refine ⟨⟨he ▸ hmodel.1, ?_⟩, ?_, ?_, Or.inr he⟩
      · simpa [step, hs, hr] using h.2
      · have hrest : (step s).result.rest = s.rest := by simp [step, hs, hr]
        simp only [rank, hrest]
        omega
      · have hrest : (step s).result.rest = s.rest := by simp [step, hs, hr]
        have hw : (step s).work = 0 := by simp [step, hs, hr]
        simp only [credit, hrest, hw]
        omega
    | cons v vs =>
      have hlen := remaining_consume s.rest hr
      by_cases hv : v ∈ s.dfs.unseen
      · have he : (step s).result.dfs = (DFSTrial.step adj s.dfs).result := by
          simp [step, DFSTrial.step, hs, hr, hf, hv]
        have hn := hmodel.2.1
        rw [← he] at hn
        have ht : (step s).result = ⟨DFSTrial.push s.dfs v, Function.update s.rest u vs⟩ := by
          simp [step, hs, hr, hv]
        have hinv := hmodel.1
        rw [← he, ht] at hinv
        have hp := consume s adj r h hr _ hinv (Finset.erase_subset _ _) (by simp [DFSTrial.push])
        have hw : (step s).work = 1 := by simp [step, hs, hr, hv]
        refine ⟨ht ▸ hp, ?_, ?_, Or.inr he⟩
        · rw [rank, ht]
          unfold rank
          rw [ht] at hn
          dsimp only at hn ⊢
          omega
        · rw [credit, hw, ht]
          unfold credit
          rw [ht] at hn
          dsimp only at hn ⊢
          omega
      · have ht : (step s).result = ⟨s.dfs, Function.update s.rest u vs⟩ := by
          simp [step, hs, hr, hv]
        have hw : (step s).work = 1 := by simp [step, hs, hr, hv]
        refine ⟨ht ▸ consume s adj r h hr _ h.1 (fun _ hm => hm) hv, ?_, ?_, ?_⟩
        · simp only [rank, ht]
          omega
        · simp only [credit, hw, ht]
          omega
        · exact Or.inl (by rw [ht])

def run (adj : V → List V) (r : V) : Job (CursorState V) :=
  Job.loop active step (rank (initial adj r)) (initial adj r)

/-- Work counts loop tests and inspected adjacency entries. Table access and
updates are abstract operations. The edge term counts list entries, including
duplicates and both orientations in symmetric adjacency lists. -/
theorem run_spec (adj : V → List V) (r : V)
    (symm : ∀ x y, y ∈ adj x → x ∈ adj y) :
    (run adj r).Meets (fun s => Good adj r s ∧ active s = false)
      (2 * Fintype.card V + 2 * remaining adj + 1) := by
  have h := Job.loop_spec active step (Good adj r) rank credit
    (fun s hs ha => let hn := progress adj r symm s hs ha
                    ⟨hn.1, hn.2.1, hn.2.2.1⟩)
    _ _ (initial_good adj r) (Nat.le_refl _)
  refine ⟨h.1, h.2.trans ?_⟩
  have hc : (Finset.univ.erase r : Finset V).card < Fintype.card V := by
    simpa using Finset.card_erase_lt_of_mem (Finset.mem_univ r)
  simp [credit, initial, DFSTrial.Initial, DFSTrial.rank]
  omega

private theorem loop_result (adj : V → List V) (r : V)
    (symm : ∀ x y, y ∈ adj x → x ∈ adj y) (fuel modelFuel : ℕ)
    (s : CursorState V) (h : Good adj r s)
    (hf : rank s ≤ fuel) (hm : DFSTrial.rank s.dfs ≤ modelFuel) :
    (Job.loop active step fuel s).result.dfs =
      (Job.loop DFSTrial.active (DFSTrial.step adj) modelFuel s.dfs).result := by
  induction fuel generalizing s modelFuel with
  | zero =>
    have inactive : active s = false := by
      cases ha : active s
      · rfl
      · have := (progress adj r symm s h ha).2.1
        omega
    have hi : DFSTrial.active s.dfs = false := inactive
    cases modelFuel <;> simp [Job.loop, hi]
  | succ fuel ih =>
    cases ha : active s with
    | false =>
      have hi : DFSTrial.active s.dfs = false := ha
      cases modelFuel <;> simp [Job.loop, ha, hi]
    | true =>
      obtain ⟨hp, hr, _, he⟩ := progress adj r symm s h ha
      have hmodelActive : DFSTrial.active s.dfs = true := ha
      have hnext : rank (step s).result ≤ fuel := by omega
      simp only [Job.loop, ha, if_true, Job.thenDo]
      rcases he with he | he
      · have hm' : DFSTrial.rank (step s).result.dfs ≤ modelFuel := by rwa [he]
        rw [ih modelFuel _ hp hnext hm', he]
      · have hdrop := (DFSTrial.advance adj r symm s.dfs h.1 hmodelActive).2.1
        cases modelFuel with
        | zero => omega
        | succ modelFuel =>
          have hm' : DFSTrial.rank (step s).result.dfs ≤ modelFuel := by rw [he]; omega
          rw [ih modelFuel _ hp hnext hm', he]
          simp [Job.loop, hmodelActive, Job.thenDo]

/-- The cursor traversal preserves the original traversal's full result,
including which discovery path is chosen for every vertex. -/
theorem run_result (adj : V → List V) (r : V)
    (symm : ∀ x y, y ∈ adj x → x ∈ adj y) :
    (run adj r).result.dfs = (DFSTrial.run adj r).result :=
  loop_result adj r symm _ _ _ (initial_good adj r) (Nat.le_refl _) (Nat.le_refl _)

/-- The same closure, parent and ancestor conclusions hold with the cursor
traversal's linear bound on probes, pops, and loop tests. -/
theorem tremaux (adj : V → List V) (r : V)
    (symm : ∀ x y, y ∈ adj x → x ∈ adj y) :
    (run adj r).Meets (fun t =>
      let s := t.dfs
      (r ∉ s.unseen ∧ s.path r = [r]) ∧
      (∀ x, x ∉ s.unseen → ∀ y ∈ adj x, y ∉ s.unseen) ∧
      (∀ x y, x ∉ s.unseen → y ∉ s.unseen → y ∈ adj x →
        s.path x <:+ s.path y ∨ s.path y <:+ s.path x) ∧
      (∀ x, x ∉ s.unseen → x ≠ r →
        ∃ p, p ∉ s.unseen ∧ x ∈ adj p ∧ s.path x = x :: s.path p))
      (2 * Fintype.card V + 2 * remaining adj + 1) := by
  refine ⟨?_, (run_spec adj r symm).2⟩
  simp only [run_result adj r symm]
  exact (DFSTrial.tremaux adj r symm).1

end CursorDFS
