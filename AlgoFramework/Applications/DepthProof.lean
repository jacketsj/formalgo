import Applications.Scan
import Bench.Depth
import Engine.Linked

namespace Applications.DepthProof

open Engine.Access Engine.Access.Linked CompilerLab

variable {n : ℕ}

def cursor (stack : List (Fin n)) : ℕ :=
  (stack.head?.map addr).getD 0

def parentAddr (s : DFSTrial.State (Fin n)) (v : Fin n) : ℕ :=
  if v ∈ s.unseen then 0 else ((s.path v).tail.head?.map addr).getD (addr v)

def Encodes (s : CursorDFS.CursorState (Fin n)) (i : ℕ) (a : Array ℕ) : Prop :=
  i = cursor s.dfs.stack ∧ Table a s.rest ∧
    ∀ v, cell a (addr v - 1) = parentAddr s.dfs v

private theorem addr_ne_zero (v : Fin n) : addr v ≠ 0 := by
  unfold addr
  omega

private theorem parentSlot_ne_head (v u : Fin n) : addr v - 1 ≠ addr u := by
  unfold addr
  omega

private theorem parentSlot_ne {v u : Fin n} (h : v ≠ u) : addr v - 1 ≠ addr u - 1 := by
  intro e
  apply h
  apply Fin.ext
  unfold addr at e
  omega

private theorem parentSlot_lt (v : Fin n) {size : ℕ} (h : 3*n+2 ≤ size) :
    addr v - 1 < size := by
  have := v.isLt
  unfold addr
  omega

private theorem parentAddr_zero (s : DFSTrial.State (Fin n)) (v : Fin n) :
    parentAddr s v = 0 ↔ v ∈ s.unseen := by
  unfold parentAddr
  by_cases hv : v ∈ s.unseen
  · simp [hv]
  · cases h : (s.path v).tail.head? <;> simp [hv, addr_ne_zero]

private theorem parent_top {adj : Fin n → List (Fin n)} {r : Fin n}
    {s : DFSTrial.State (Fin n)} (inv : DFSTrial.Invariant adj r s)
    {u : Fin n} {tail : List (Fin n)} (hs : s.stack = u :: tail) :
    (if parentAddr s u = addr u then 0 else parentAddr s u) = cursor tail := by
  obtain ⟨seen, path⟩ := inv.1 [] u tail hs
  cases tail with
  | nil => simp [parentAddr, seen, path, cursor]
  | cons p ps =>
    have ne : p ≠ u := by
      intro e
      subst p
      have h := (inv.1 [u] u ps hs).2
      rw [h] at path
      have len := congrArg List.length path
      simp at len
    have addr_ne : addr p ≠ addr u := by
      intro e
      apply ne
      apply Fin.ext
      unfold addr at e
      omega
    simp [parentAddr, seen, path, cursor, addr_ne]

private theorem parent_push {s : DFSTrial.State (Fin n)} {u v : Fin n}
    {tail : List (Fin n)} (hs : s.stack = u :: tail) (x : Fin n) :
    parentAddr (DFSTrial.push s v) x =
      if x = v then addr u else parentAddr s x := by
  by_cases hx : x = v
  · subst x
    simp [parentAddr, DFSTrial.push, hs]
  · simp [parentAddr, DFSTrial.push, hx]

private theorem writeReturn (a : Array ℕ) (i x r : ℕ) :
    (((fun _ : Unit => r) <$> write i x).run a) = (r, a.setIfInBounds i x) := rfl

private theorem request_step {adj : Fin n → List (Fin n)} {r : Fin n}
    {s : CursorDFS.CursorState (Fin n)} {i : ℕ} {a : Array ℕ} {cap : ℕ}
    (good : CursorDFS.Good adj r s) (active : CursorDFS.active s = true)
    (rep : Encodes s i a) (size : a.size = cap) (bound : 3*n+2 ≤ cap) :
    let run := (Scan.depth cap i 0).run a
    run.2.size = cap ∧ Encodes (CursorDFS.step s).result run.1 run.2 := by
  obtain ⟨hc, table, parents⟩ := rep
  cases hs : s.dfs.stack with
  | nil => simp [CursorDFS.active, DFSTrial.active, hs] at active
  | cons u tail =>
    have hi : i = addr u := by simpa [hs, cursor] using hc
    rw [hi]
    cases hr : s.rest u with
    | nil =>
      have headZero := table.empty u hr
      have next := parent_top good.1 hs
      walk_step [Scan.depth, headZero, eq_self, parents u, next]
      refine ⟨size, ?_, ?_, ?_⟩
      · simp [CursorDFS.step, hs, hr]
      · simpa [CursorDFS.step, hs, hr] using table
      · simpa [CursorDFS.step, hs, hr, parentAddr] using parents
    | cons v vs =>
      let e := cell a (addr u)
      let b := a.setIfInBounds (addr u) (cell a (e-1))
      obtain ⟨edge, endpoint, table'⟩ := table.pop u v vs hr (by omega)
      change e ≠ 0 at edge
      change cell a e = addr v at endpoint
      have head : cell a (addr u) = e := rfl
      have updated : a.setIfInBounds (addr u) (cell a (e-1)) = b := rfl
      have parent' (x : Fin n) : cell b (addr x - 1) = parentAddr s.dfs x := by
        simp [b, cell_write, parentSlot_ne_head, parents]
      have bs : b.size = cap := by simpa [b] using size
      by_cases hv : v ∈ s.dfs.unseen
      · have fresh : parentAddr s.dfs v = 0 := (parentAddr_zero _ _).mpr hv
        have output (x : Fin n) :
            cell (b.setIfInBounds (addr v - 1) (addr u)) (addr x - 1) =
              parentAddr (DFSTrial.push s.dfs v) x := by
          rw [cell_write, parent_push hs x]
          have hb := parentSlot_lt v (by omega : 3*n+2 ≤ b.size)
          by_cases hx : x = v
          · subst x
            simp [hb]
          · simp [parentSlot_ne hx, hx, parent']
        walk_step [Scan.depth, head, edge, endpoint, updated, parent' v, fresh, eq_self, writeReturn, bs, true_and]
        exact ⟨by simp [CursorDFS.step, hs, hr, hv, DFSTrial.push, cursor],
          by simpa [CursorDFS.step, hs, hr, hv] using table'.mark v (addr u),
          by simpa [CursorDFS.step, hs, hr, hv] using output⟩
      · have seen : parentAddr s.dfs v ≠ 0 := fun h => hv ((parentAddr_zero _ _).mp h)
        walk_step [Scan.depth, head, edge, endpoint, updated, parent' v, seen, bs, true_and]
        exact ⟨by simp [CursorDFS.step, hs, hr, hv, cursor],
          by simpa [CursorDFS.step, hs, hr, hv] using table', by simpa [CursorDFS.step, hs, hr, hv] using parent'⟩

private theorem walk_simulate {adj : Fin n → List (Fin n)} {r : Fin n}
    (symm : ∀ x y, y ∈ adj x → x ∈ adj y) {cap : ℕ} (bound : 3*n+2 ≤ cap)
    (fuel modelFuel : ℕ) (s : CursorDFS.CursorState (Fin n)) (i : ℕ) (a : Array ℕ)
    (good : CursorDFS.Good adj r s) (rep : Encodes s i a) (size : a.size = cap)
    (enough : CursorDFS.rank s ≤ fuel) (modelEnough : CursorDFS.rank s ≤ modelFuel) :
    let out := (walk Scan.depth cap 0 fuel i).run a
    Encodes (Job.loop CursorDFS.active CursorDFS.step modelFuel s).result out.1 out.2 := by
  induction fuel generalizing modelFuel s i a with
  | zero =>
    have off : CursorDFS.active s = false := by
      cases h : CursorDFS.active s
      · rfl
      · have := (CursorDFS.progress adj r symm s good h).2.1
        omega
    cases modelFuel <;> simpa [Job.loop, off, walk_run_zero_fuel] using rep
  | succ fuel ih =>
    cases ha : CursorDFS.active s with
    | false =>
      have stack : s.dfs.stack = [] := by simpa [CursorDFS.active, DFSTrial.active] using ha
      have zero : i = 0 := by simp [rep.1, stack, cursor]
      subst i
      cases modelFuel <;> simpa [Job.loop, ha, walk_run_zero_cursor] using rep
    | true =>
      have nonzero : i ≠ 0 := by
        cases hs : s.dfs.stack with
        | nil => simp [CursorDFS.active, DFSTrial.active, hs] at ha
        | cons u tail => simpa [rep.1, hs, cursor] using addr_ne_zero u
      obtain ⟨nextGood, ranks, _, _⟩ := CursorDFS.progress adj r symm s good ha
      obtain ⟨nextSize, nextRep⟩ := request_step good ha rep size bound
      cases modelFuel with
      | zero => omega
      | succ modelFuel =>
        rw [walk_run_succ _ _ _ _ _ _ nonzero]
        simp only [Job.loop, ha, if_true, Job.thenDo]
        exact ih modelFuel _ _ _ nextGood nextRep nextSize (by omega) (by omega)

def ParentResult (d : Offline.Image) (ys : List ℕ) : Prop :=
  ∀ (n : ℕ) (adj : Fin n → List (Fin n)) (r : Fin n) (order : List (Fin n)),
    (∀ x y, y ∈ adj x → x ∈ adj y) →
    3*n+2 ≤ d.capacity →
    CursorDFS.rank (CursorDFS.initial adj r) ≤ d.capacity →
    Encodes (CursorDFS.initial adj r) d.cursor d.initial →
    d.output = order.map (fun v => addr v - 1) →
    ys = order.map (parentAddr (DFSTrial.run adj r).result)

theorem correct : MachineKit.Refines (Offline.spec Scan.depth) (Offline.task ParentResult) := by
  apply Offline.verify
  intro d n adj r order symm bound enough enc outputs
  have size := d.initial_size
  have res := walk_simulate symm bound d.capacity _ _ _ _
    (CursorDFS.initial_good adj r) enc size enough (Nat.le_refl _)
  have final (v : Fin n) : cell (d.compute Scan.depth).2 (addr v - 1) =
      parentAddr (DFSTrial.run adj r).result v := by
    rw [← CursorDFS.run_result adj r symm]
    exact res.2.2 v
  simp only [Offline.Image.result, outputs, List.map_map, Function.comp_def, final]

end Applications.DepthProof
