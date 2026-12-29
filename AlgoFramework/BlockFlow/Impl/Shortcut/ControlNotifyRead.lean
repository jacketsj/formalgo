import BlockFlow.Impl.Shortcut.ControlReverseHeap

/-! A reverse notification cursor reads the last item of
its remaining logical prefix. Physical writes only update
its cursor, preserving all earlier notifications. The
queue's right-to-left measured batch has the corresponding
append law. -/

namespace BlockFlow.Impl.Shortcut.StoreWords

open Engine Engine.Library Engine.Library.ShortcutControlWords Engine.Priority BlockFlow.Gen.Shortcut

variable {V : Type} [DecidableEq V] {k : Nat}

/-- Exact unvisited prefix of the original notification list. -/
def pending (idx : V ↪ Fin k) (x : WordState) (vs : List V) : Prop :=
  (touched x).take (notificationCount x-notificationCursor x) = vs.map (fun v => (idx v).val)

-- Sketch: The remaining cursor interval has the exact
-- length of the pending list. Its last index retrieves
-- the last pending endpoint from the physical array.
theorem pending_read {idx : V ↪ Fin k} {x : WordState} {vs : List V} {v : V}
    (h : pending idx x (vs++[v])) (hcap : notificationCount x ≤ (touched x).length) :
    notificationCursor x < notificationCount x ∧ reverseNotification x = (idx v).val := by
  have hl := congrArg List.length h
  simp only [pending,List.length_take,List.length_map,List.length_append,List.length_singleton] at hl
  rw [Nat.min_eq_left (Nat.sub_le _ _ |>.trans hcap)] at hl
  have hc : notificationCursor x < notificationCount x := by omega
  have hi : notificationCount x-1-notificationCursor x = vs.length := by omega
  have he := congrArg (fun xs : List Nat => xs[vs.length]?) h
  change ((touched x).take (notificationCount x-notificationCursor x))[vs.length]? = _ at he
  rw [List.getElem?_take_of_lt (by omega : vs.length < notificationCount x-notificationCursor x)] at he
  simp at he
  refine ⟨hc,?_⟩
  unfold reverseNotification Coordinates.read
  rw [hi,he]
  rfl

-- Sketch: Advancing the cursor consumes precisely the last
-- pending list entry. Taking the shorter prefix ignores all
-- already visited entries; the underlying buffer is unchanged.
theorem pending_advance {idx : V ↪ Fin k} {x y : WordState} {vs : List V} {v : V}
    (h : pending idx x (vs++[v])) (hcap : notificationCount x ≤ (touched x).length)
    (hc : notificationCursor y=notificationCursor x+1) (ht : touched y=touched x)
    (hn : notificationCount y=notificationCount x) : pending idx y vs := by
  have hl := congrArg List.length h
  simp only [pending,List.length_take,List.length_map,List.length_append,List.length_singleton] at hl
  rw [Nat.min_eq_left ((Nat.sub_le _ _).trans hcap)] at hl
  have he := congrArg (List.take vs.length) h
  change ((touched x).take (notificationCount x-notificationCursor x)).take vs.length = _ at he
  rw [List.take_take,Nat.min_eq_left (by omega)] at he
  have hm : ((vs++[v]).map (fun v => (idx v).val)).take vs.length = vs.map (fun v => (idx v).val) := by simp [List.map_append,List.take_append]
  rw [hm] at he
  unfold pending
  rw [hc,ht,hn,show notificationCount x-(notificationCursor x+1)=vs.length by omega]
  exact he

-- Sketch: A right-to-left batch first inserts its suffix,
-- then its prefix. Recurse over the prefix and add their
-- exact comparison counter contributions.
theorem push_batch_append {A : Type} {key : A → Nat} (Q : Queue A key)
    (push : A → Q.Rep → Q.Rep × Nat) (xs ys : List A) (q : Q.Rep) :
    Q.pushAllMeasured push (xs++ys) q =
      let a := Q.pushAllMeasured push ys q
      let b := Q.pushAllMeasured push xs a.1
      (b.1,b.2+a.2) := by
  induction xs with
  | nil => simp [Queue.pushAllMeasured]
  | cons x xs ih =>
    simp only [List.cons_append,Queue.pushAllMeasured,ih]
    congr 1
    omega

end BlockFlow.Impl.Shortcut.StoreWords
