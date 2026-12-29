import Engine.BatchKernel
import Engine.Range
import Engine.Expansion

/-! A batch of arbitrary metered requests expands to an indexed loop. Each
iteration invokes the original request kernel and replaces only the consumed
array entry by its reply. -/
namespace Engine.Kernel

variable {S : Type}

section Rows
variable {A : Type} [Inhabited A]

/-- Stage the current request, run the handler on its own state and request,
then write the reply to the current index and advance the counter. -/
def batchRowStep (p : Kernel (S × A) (S × A)) :
    Kernel ((List A × S) × Nat) ((List A × S) × Nat) :=
  (act (fun x => ((x.1.1, x.2), (x.1.2, (x.1.1[x.2]?).getD default)))).thenDo
    ((p.second (List A × Nat)).thenDo
      (act (fun x => ((x.1.1.set x.1.2 x.2.2, x.2.1), x.1.2 + 1))))

/-- On entry, the prefix already consists of replies and the suffix of requests. -/
theorem batchRowStep_run {p : Kernel (S × A) (S × A)} {s t : S} {a b : A} {k : Nat}
    (pre rest : List A) (h : p.run (s, a) (t, b) k) :
    (batchRowStep p).run ((pre ++ a :: rest, s), pre.length)
      (((pre ++ [b]) ++ rest, t), (pre ++ [b]).length) (1 + (k + 1)) := by
  have hset : (pre ++ a :: rest).set pre.length b = (pre ++ [b]) ++ rest := by
    rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
    simp [List.set, List.append_assoc]
  refine ⟨((pre ++ a :: rest, pre.length), (s, a)), 1, k + 1, ⟨?_, rfl⟩,
    ⟨((pre ++ a :: rest, pre.length), (t, b)), k, 1, ⟨h, rfl⟩, ⟨?_, rfl⟩, rfl⟩, rfl⟩
  · simp
  · simp [hset]

/-- A finite conversation is a loop starting at any already processed prefix.
The cost reserves two units for the outer counter initialization and projection. -/
private theorem batch_repeat {p : Kernel (S × A) (S × A)}
    {s t : S} {xs ys : List A} {k : Nat} (h : Conversation p s xs t ys k)
    (pre : List A) :
    ∃ j, Repeat (fun x : (List A × S) × Nat => x.2 < x.1.1.length) (batchRowStep p)
      ((pre ++ xs, s), pre.length) ((pre ++ ys, t), (pre ++ ys).length) j ∧ j + 2 ≤ 3 * k := by
  induction h generalizing pre with
  | nil s =>
    simp only [List.append_nil]
    exact ⟨1, Repeat.stop (Nat.lt_irrefl _), by decide⟩
  | @cons s t u a b xs ys k j hm ht ih =>
    obtain ⟨j', hr, hc⟩ := ih (pre ++ [b])
    have hg : pre.length < (pre ++ a :: xs).length := by simp
    have hstep := batchRowStep_run pre xs hm
    have hloop := Repeat.step (body := batchRowStep p) (g := fun x => x.2 < x.1.1.length)
      (x := ((pre ++ a :: xs, s), pre.length)) hg hstep hr
    refine ⟨1 + (1 + (k + 1)) + j', ?_, by omega⟩
    simpa only [List.append_assoc, List.singleton_append] using hloop

/-- Expand any batch run to an indexed loop, preserving the entire final state
and replies within three times the abstract work. -/
theorem batch_rows_to_range (p : Kernel (S × A) (S × A)) {x y : List A × S} {k : Nat}
    (h : (batch p).run x y k) :
    ∃ j, (rangeLoop (fun x => x.1.length) (batchRowStep p)).run x y j ∧ j ≤ 3 * k := by
  obtain ⟨j, hr, hc⟩ := batch_repeat h []
  refine ⟨1 + (j + 1), ?_, by omega⟩
  refine ⟨(x, 0), 1, j + 1, ⟨rfl, rfl⟩,
    ⟨(y, y.1.length), j, 1, ?_, ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  change Repeat (fun z : (List A × S) × Nat => z.2 < z.1.1.length)
    (batchRowStep p) (x, 0) (y, y.1.length) j
  simpa only [List.nil_append, List.length_nil] using hr

theorem batch_rows (p : Kernel (S × A) (S × A)) :
    Expansion (batch p) (rangeLoop (fun x => x.1.length) (batchRowStep p)) 3 :=
  ⟨fun _ _ _ h => batch_rows_to_range p h⟩

end Rows

/-- Natural-word specialisation retained for existing clients. -/
def batchStep (p : Kernel (S × Nat) (S × Nat)) :
    Kernel ((List Nat × S) × Nat) ((List Nat × S) × Nat) := batchRowStep p

theorem batchStep_run {p : Kernel (S × Nat) (S × Nat)} {s t : S} {a b k : Nat}
    (pre rest : List Nat) (h : p.run (s, a) (t, b) k) :
    (batchStep p).run ((pre ++ a :: rest, s), pre.length)
      (((pre ++ [b]) ++ rest, t), (pre ++ [b]).length) (1 + (k + 1)) :=
  batchRowStep_run pre rest h

theorem batch_to_range (p : Kernel (S × Nat) (S × Nat)) {x y : List Nat × S} {k : Nat}
    (h : (batch p).run x y k) :
    ∃ j, (rangeLoop (fun z => z.1.length) (batchStep p)).run x y j ∧ j ≤ 3 * k :=
  batch_rows_to_range p h

theorem batch_expansion (p : Kernel (S × Nat) (S × Nat)) :
    Expansion (batch p) (rangeLoop (fun x => x.1.length) (batchStep p)) 3 :=
  batch_rows p

end Engine.Kernel
