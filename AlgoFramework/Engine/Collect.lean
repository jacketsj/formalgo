import Engine.Allocate
import Engine.BatchKernel
import Engine.Range
import Engine.Projection

/-! When request and reply types differ, a batch retains its input list and
collects the replies in separately initialized storage. The final public
projection discards the input list. -/
namespace Engine.Kernel
variable {A S I O : Type} [Inhabited I]

/-- Initialize a packed array of default-valued rows. -/
def allocateRows (O : Type) [Inhabited O] (len : A → Nat) : Kernel A (A × List O) where
  run x y k := y = (x, List.replicate (len x) default) ∧ k = len x + 1

/-- Retain the input list, service state, and output list in that order.
Only the current request and counter move into the handler's frame. -/
def collectRowsStep (p : Kernel (S × I) (S × O)) :
    Kernel (((List I × S) × List O) × Nat) (((List I × S) × List O) × Nat) :=
  (act (fun x => ((x.1.1.1, (x.1.1.2, (x.1.1.1[x.2]?).getD default)), (x.1.2, x.2)))).thenDo
    (((p.second (List I)).first (List O × Nat)).thenDo
      (act (fun x => (((x.1.1, x.1.2.1), x.2.1.set x.2.2 x.1.2.2), x.2.2 + 1))))

/-- One iteration consumes the next request and replaces the corresponding
unfilled output row with its reply. -/
theorem collectRowsStep_run {p : Kernel (S × I) (S × O)} {s t : S} {a : I} {b : O} {k : Nat}
    (pre rest : List I) (done : List O) (fill : O) (hlen : done.length = pre.length)
    (h : p.run (s, a) (t, b) k) :
    (collectRowsStep p).run
      (((pre ++ a :: rest, s), done ++ List.replicate (a :: rest).length fill), pre.length)
      (((pre ++ a :: rest, t), (done ++ [b]) ++ List.replicate rest.length fill),
        (pre ++ [a]).length)
      (1 + (k + 1)) := by
  have hget : ((pre ++ a :: rest)[pre.length]?).getD default = a := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have hset : (done ++ List.replicate (a :: rest).length fill).set pre.length b =
      (done ++ [b]) ++ List.replicate rest.length fill := by
    rw [← hlen, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
    simp [List.replicate_succ, List.append_assoc]
  refine ⟨((pre ++ a :: rest, (s, a)),
    (done ++ List.replicate (a :: rest).length fill, pre.length)),
    1, k + 1, ⟨?_, rfl⟩, ?_, rfl⟩
  · simp only [hget]
  · exact ⟨((pre ++ a :: rest, (t, b)),
      (done ++ List.replicate (a :: rest).length fill, pre.length)),
      k, 1, ⟨⟨h, rfl⟩, rfl⟩, ⟨by
        change (((pre ++ a :: rest, t), (done ++ [b]) ++ List.replicate rest.length fill),
          (pre ++ [a]).length) = (((pre ++ a :: rest, t),
            (done ++ List.replicate (a :: rest).length fill).set pre.length b), pre.length + 1)
        rw [hset]
        simp, rfl⟩, rfl⟩

private theorem collectRows_repeat {p : Kernel (S × I) (S × O)}
    {s t : S} {xs : List I} {ys : List O} {k : Nat} (h : Conversation p s xs t ys k)
    (pre : List I) (done : List O) (fill : O) (hlen : done.length = pre.length) :
    Repeat (fun x : ((List I × S) × List O) × Nat => x.2 < x.1.1.1.length) (collectRowsStep p)
      (((pre ++ xs, s), done ++ List.replicate xs.length fill), pre.length)
      (((pre ++ xs, t), done ++ ys), (pre ++ xs).length) (k + 2 * xs.length) := by
  induction h generalizing pre done with
  | nil s =>
    simp only [List.append_nil, List.length_nil, List.replicate_zero, Nat.mul_zero, Nat.add_zero]
    exact Repeat.stop (Nat.lt_irrefl _)
  | @cons s t u a b xs ys k j hm _ ih =>
    have hlen' : (done ++ [b]).length = (pre ++ [a]).length := by simp [hlen]
    have ht := ih (pre ++ [a]) (done ++ [b]) hlen'
    have hstep := collectRowsStep_run pre xs done fill hlen hm
    simp only [List.append_assoc, List.singleton_append] at ht hstep
    have hg : pre.length < (pre ++ a :: xs).length := by simp
    have hloop := Repeat.step (g := fun x => x.2 < x.1.1.1.length) hg hstep ht
    have he : 1 + (1 + (k + 1)) + (j + 2 * xs.length) = (1 + k + j) + 2 * (a :: xs).length := by
      simp only [List.length_cons]
      omega
    rw [he] at hloop
    simpa only [List.append_assoc, List.singleton_append] using hloop

omit [Inhabited I] in
theorem Conversation.length_add_one_le {p : Kernel (S × I) (S × O)}
    {s t : S} {xs : List I} {ys : List O} {k : Nat} (h : Conversation p s xs t ys k) :
    xs.length + 1 ≤ k := by
  induction h with
  | nil => simp
  | cons _ _ ih => simp only [List.length_cons]; omega

section Generic
variable [Inhabited O]

/-- Collect replies of any fixed row type into a fresh initialized array. -/
def collectRows (p : Kernel (S × I) (S × O)) : Kernel (List I × S) ((List I × S) × List O) :=
  (allocateRows O (fun x => x.1.length)).thenDo
    (rangeLoop (fun x => x.1.1.length) (collectRowsStep p))

theorem collectRows_run (p : Kernel (S × I) (S × O)) {x : List I × S} {y : List O × S} {k : Nat}
    (h : (batch p).run x y k) :
    ∃ j, (collectRows p).run x ((x.1, y.2), y.1) j ∧ j ≤ 4 * k := by
  have hr := collectRows_repeat h [] [] default rfl
  simp only [List.nil_append, List.length_nil] at hr
  have hcount := Conversation.length_add_one_le h
  let n := x.1.length
  refine ⟨n + 1 + (1 + (k + 2 * n + 1)), ?_, by dsimp [n]; omega⟩
  exact ⟨(x, List.replicate n default), n + 1, 1 + (k + 2 * n + 1), ⟨rfl, rfl⟩,
    ⟨((x, List.replicate n default), 0), 1, k + 2 * n + 1, ⟨rfl, rfl⟩,
      ⟨(((x.1, y.2), y.1), n), k + 2 * n, 1, hr, ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- The final projection observes precisely the reply list and evolved
service state, independent of the retained request storage. -/
theorem batch_collectRows (p : Kernel (S × I) (S × O)) :
    Projection id (fun z => (z.2, z.1.2)) (batch p) (collectRows p) 4 where
  run := by
    intro x y k hr
    obtain ⟨j, hrun, hbound⟩ := collectRows_run p hr
    exact ⟨((x.1, y.2), y.1), j, hrun, rfl, hbound⟩

end Generic

/-- The word-array specialization uses the ordinary allocation primitive. -/
def collect (p : Kernel (S × I) (S × Nat)) : Kernel (List I × S) ((List I × S) × List Nat) :=
  (allocate (fun x => x.1.length) (fun _ => 0)).thenDo
    (rangeLoop (fun x => x.1.1.length) (collectRowsStep p))

theorem batch_collect (p : Kernel (S × I) (S × Nat)) :
    Projection id (fun z => (z.2, z.1.2)) (batch p) (collect p) 4 :=
  batch_collectRows p

end Engine.Kernel
