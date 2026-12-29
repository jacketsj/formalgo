import MachineKit.MobileFirst
import MachineKit.MobileAssign
import MachineKit.Field
import MachineKit.Expansion

/-! # Reuse a compiled mobile program on the second component of a product

Composes `Mobile.first` with constant-cost layout swaps so a cached
`Mobile` implementation can be lifted past a retained left component
without recompiling its proof tree.
-/

namespace MachineKit.Control
open Engine Formalgo.Lib.IR Layout Handles

namespace Mobile

private theorem eval_split {W : Nat} {env : Env} {es : List Expr} {xs ys : List Nat}
    (h : evalExprs W env es = some (xs ++ ys)) :
    evalExprs W env (es.take xs.length) = some xs ∧
      evalExprs W env (es.drop xs.length) = some ys := by
  induction xs generalizing es with
  | nil => exact ⟨rfl, h⟩
  | cons x xs ih =>
    cases es with
    | nil => simp [evalExprs] at h
    | cons e es =>
      simp only [evalExprs, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, List.cons_append] at h
      obtain ⟨n, he, ns, hn, heq⟩ := h
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain ⟨h₁, h₂⟩ := ih hn
      exact ⟨by simp [evalExprs, he, h₁], h₂⟩

private def swapTerms (A B : Type) [Layout A] [Layout B] :
    Terms (ready (A × B) 0) (Prod.swap : A × B → B × A) :=
  let root := (Field.root (A × B) 0).terms
  let first : Terms (ready (A × B) 0) (Prod.fst : A × B → A) :=
    ⟨root.exprs.take (width (A := A)), fun {W x st} h => by
      have := (eval_split (xs := fields x.1) (ys := fields x.2) (root.sound h)).1
      rwa [Layout.length] at this⟩
  let second : Terms (ready (A × B) 0) (Prod.snd : A × B → B) :=
    ⟨root.exprs.drop (width (A := A)), fun {W x st} h => by
      have := (eval_split (xs := fields x.1) (ys := fields x.2) (root.sound h)).2
      rwa [Layout.length] at this⟩
  second.pair first

private def swapOrder (A B : Type) [Layout A] [Layout B] : List Nat :=
  List.range' (count (A := A)) (count (A := B)) ++ List.range (count (A := A))

private theorem swapOrder_nodup (A B : Type) [Layout A] [Layout B] :
    (swapOrder A B).Nodup := by
  unfold swapOrder
  rw [List.nodup_append]
  refine ⟨List.nodup_range', List.nodup_range, ?_⟩
  intro a ha b hb heq
  rw [List.mem_range'] at ha
  rw [List.mem_range] at hb
  omega

private theorem swapOrder_valid (A B : Type) [Layout A] [Layout B] :
    ∀ i ∈ swapOrder A B, i < count (A := A × B) := by
  intro i hi
  unfold swapOrder at hi
  rcases List.mem_append.mp hi with h | h
  · rw [List.mem_range'] at h
    change i < count (A := A) + count (A := B)
    omega
  · rw [List.mem_range] at h
    change i < count (A := A) + count (A := B)
    omega

private theorem swapOrder_arrays (A B : Type) [Layout A] [Layout B] (x : A × B) :
    arrays (Prod.swap x) =
      (swapOrder A B).map (fun i => ((arrays x)[i]?).getD #[]) := by
  change arrays x.2 ++ arrays x.1 = _
  unfold swapOrder
  rw [List.map_append]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < count (A := B) := by simpa using hi
      have hlen : (arrays x.1).length = count (A := A) := blocks x.1
      have hidx : count (A := A) + i < (arrays x.1 ++ arrays x.2).length := by
        rw [List.length_append, hlen, blocks]; omega
      simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
      change (arrays x.2)[i] = ((arrays x.1 ++ arrays x.2)[count (A := A) + i]?).getD #[]
      rw [List.getElem?_eq_getElem hidx, Option.getD_some,
        List.getElem_append_right (by omega)]
      congr 1; omega
  · apply List.ext_getElem
    · simp
    · intro i hi _
      have hi' : i < count (A := A) := by simpa using hi
      have hlen : (arrays x.1).length = count (A := A) := blocks x.1
      have hidx : i < (arrays x.1 ++ arrays x.2).length := by
        rw [List.length_append, hlen]; omega
      simp only [List.getElem_map, List.getElem_range]
      change (arrays x.1)[i] = ((arrays x.1 ++ arrays x.2)[i]?).getD #[]
      rw [List.getElem?_eq_getElem hidx, Option.getD_some,
        List.getElem_append_left (by omega)]

/-- Swap the two components of a pair in constant time. -/
def swap (A B : Type) [Layout A] [Layout B] :
    Mobile (Kernel.act (Prod.swap : A × B → B × A)) 0 :=
  Mobile.assign (swapTerms A B) (swapOrder A B)
    (Selection.of_map Prod.swap (swapOrder A B)
      (swapOrder_nodup A B) (swapOrder_valid A B) (swapOrder_arrays A B))

private def liftLimit {A B : Type} [Layout A] [Layout B] {p : Kernel A B}
    {l L : Nat} (c : Mobile p l) (h : l ≤ L) : Mobile p L where
  stmt := c.stmt
  formed := c.formed
  factor := c.factor
  range := c.range
  sound := by
    intro W x y k st hp hr
    have hroom := hr.room
    have hr' : Resident l W x st :=
      ⟨by omega, hr.input, hr.output, hr.heap, hr.space, hr.bounded, hr.fits, hr.values⟩
    obtain ⟨out, steps, run, hs, ht⟩ := c.sound hp hr'
    have hw := c.range.covers W k
    exact ⟨out, steps, run, ⟨hr.room.trans_le hw, hs.input, hs.output, hs.heap, hs.space,
      hs.bounded, hs.fits, hs.values⟩, ht⟩

/-- Lift a compiled `Mobile` implementation to the second component of a product
without recompiling its proof tree. -/
def second {A B : Type} [Layout A] [Layout B] {limit : Nat} {p : Kernel A B}
    (a : Mobile p limit) (C : Type) [Layout C] : Mobile (p.second C) limit :=
  let s1 := liftLimit (swap C A) (Nat.zero_le limit)
  let mid := a.first C
  let s2 := liftLimit (swap B C) (Nat.zero_le limit)
  let all := (s1.thenDo mid).thenDo s2
  { stmt := all.stmt
    formed := all.formed
    factor := 3 * all.factor
    range := all.range.scale 3
    sound := by
      rintro W ⟨c, x⟩ ⟨c', y⟩ k st ⟨hp, hc⟩ hr
      change c' = c at hc
      subst c'
      have hk : 0 < k := by
        obtain ⟨midSt, _, _, hmidRes, _⟩ :=
          s1.sound (x := (c, x)) (y := (x, c)) (k := 1) ⟨rfl, rfl⟩ hr
        let s0 : State := Handles.Isolation.localState midSt (width (A := A)) (count (A := A))
        obtain ⟨u, j, hrun, _, hj⟩ := a.sound hp (Handles.Isolation.front hmidRes)
        let t0 : State := { s0 with
          env := fun v => if v % 4 = 0 then s0.env (v / 4) else if v % 4 = 1 then v / 4 else 0 }
        have hgap : t0.env Handles.gap = 0 := by
          change (if 3 % 4 = 0 then s0.env (3 / 4) else if 3 % 4 = 1 then 3 / 4 else 0) = 0
          simp
        have hptr : ∀ b, t0.env (Handles.ptr b) = b := fun b => by
          change (if (4 * b + 1) % 4 = 0 then s0.env ((4 * b + 1) / 4)
            else if (4 * b + 1) % 4 = 1 then (4 * b + 1) / 4 else 0) = b
          have h1 : (4 * b + 1) % 4 = 1 := by omega
          have h2 : (4 * b + 1) / 4 = b := by omega
          simp [h1, h2]
        have haddr : ∀ b, Handles.address s0.heap.length t0.env b = b := fun b => by
          unfold Handles.address
          split_ifs
          · exact hptr b
          · rw [hgap, Nat.add_zero]
        have hview : Handles.View s0.heap.length s0 t0 := by
          refine ⟨fun i => ?_, rfl, rfl, le_rfl, ?_, fun i j heq => ?_, fun b => ?_⟩
          · change (if (4 * i) % 4 = 0 then s0.env ((4 * i) / 4)
              else if (4 * i) % 4 = 1 then (4 * i) / 4 else 0) = s0.env i
            simp
          · change s0.heap.length = s0.heap.length + t0.env Handles.gap
            rw [hgap, Nat.add_zero]
          · rwa [haddr, haddr] at heq
          · rw [haddr]
        let V := max (a.range.eval W k) (s0.heap.length + j + 2)
        have hV1 : 1 < V := by omega
        have hV2 : a.range.eval W k ≤ V := le_max_left _ _
        have hV3 : t0.heap.length + j < V := by change s0.heap.length + j < V; omega
        obtain ⟨_, j', hexec, _, _, hj'⟩ := hrun.exec hV1 hV2 hview hV3
        have hpos : 0 < j' := hexec.steps_pos
        have hjpos : 0 < j := Nat.lt_of_lt_of_le hpos hj'
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.mul_zero] at hj
        omega
      have hrun : (((Kernel.act (Prod.swap : C × A → A × C)).thenDo (p.first C)).thenDo
          (Kernel.act (Prod.swap : B × C → C × B))).run (c, x) (c, y) (1 + k + 1) :=
        ⟨(y, c), 1 + k, 1, ⟨(x, c), 1, k, ⟨rfl, rfl⟩, ⟨hp, rfl⟩, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
      obtain ⟨out, steps, run, hout, hsteps⟩ := all.sound hrun hr
      have hle : all.range.eval W (1 + k + 1) ≤ (all.range.scale 3).eval W k :=
        all.range.mono le_rfl (by omega)
      refine ⟨out, steps, run.widen hle, hout.widen hle, ?_⟩
      calc steps ≤ all.factor * (1 + k + 1) := hsteps
        _ ≤ all.factor * (3 * k) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * all.factor * k := by rw [Nat.mul_left_comm, Nat.mul_assoc] }

end Mobile
end MachineKit.Control
