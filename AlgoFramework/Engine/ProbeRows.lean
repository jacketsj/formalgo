import Engine.Fuel
import Engine.Reserve
import Engine.BatchKernel

/-! A bounded pass may return an incomplete table of replies. A
successful pass has replaced every entry of the table, even if a
previous pass left arbitrary data there. -/
namespace Engine.Kernel

variable {S I O : Type} [Inhabited I]

private def writeOne (q : Kernel ((S × I) × Nat) ((S × O) × Nat)) :
    Kernel (((List I × List O) × Nat) × S × Nat) (((List I × List O) × Nat) × S × Nat) :=
  (act (fun x => (x.1, ((x.2.1, (x.1.1.1[x.1.2]?).getD default), x.2.2)))).thenDo
    ((q.second ((List I × List O) × Nat)).thenDo
      (act (fun x => (((x.1.1.1, x.1.1.2.set x.1.2 x.2.1.2), x.1.2 + 1),
        (x.2.1.1, x.2.2 - 1)))))

private def writable (x : ((List I × List O) × Nat) × S × Nat) : Prop :=
  x.1.2 < x.1.1.1.length ∧ x.2.2 ≠ 0

/-- Fill as many output rows as permitted by the allowance. Leave
the original input untouched, with the unused allowance in the last field. -/
def probeRows (q : Kernel ((S × I) × Nat) ((S × O) × Nat)) :
    Kernel (((List I × List O) × S) × Nat) (((List I × List O) × S) × Nat) :=
  (act (fun x => ((x.1.1, 0), (x.1.2, x.2)))).thenDo
    ((loop writable (writeOne q)).thenDo
      (act (fun x => ((x.1.1, x.2.1), x.2.2 - 1))))

private theorem writeOne_run {q : Kernel ((S × I) × Nat) ((S × O) × Nat)}
    {s : S} {i : I} {n m j : Nat} {z : S × O} (pre rest : List I)
    (done : List O) (v : O) (out : List O) (len : done.length = pre.length)
    (h : q.run ((s, i), n) (z, m) j) :
    (writeOne q).run (((pre ++ i :: rest, done ++ v :: out), pre.length), (s, n))
      (((pre ++ i :: rest, (done ++ [z.2]) ++ out), pre.length + 1),
        (z.1, m - 1)) (1 + (j + 1)) := by
  have hget : ((pre ++ i :: rest)[pre.length]?).getD default = i := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have hset : (done ++ v :: out).set pre.length z.2 = (done ++ [z.2]) ++ out := by
    rw [← len, List.set_append_right _ _ le_rfl, Nat.sub_self]
    simp
  let state := ((pre ++ i :: rest, done ++ v :: out), pre.length)
  refine ⟨(state, ((s, i), n)), 1, j + 1, ⟨?_, rfl⟩,
    ⟨(state, (z, m)), j, 1, ⟨h, rfl⟩, ⟨?_, rfl⟩, rfl⟩, rfl⟩
  · simp only [state, hget]
  · simp only [state, hset]

private theorem writeMany {p : Kernel (S × I) (S × O)}
    {q : Kernel ((S × I) × Nat) ((S × O) × Nat)} {c : Nat} (clock : Fuel p q c)
    {s t : S} {xs : List I} {ys : List O} {k : Nat} (h : Conversation p s xs t ys k)
    (pre : List I) (done out : List O) (same : done.length = pre.length)
    (room : out.length = xs.length) (n : Nat) :
    ∃ u zs idx j, Repeat writable (writeOne q)
      (((pre ++ xs, done ++ out), pre.length), (s, n))
      (((pre ++ xs, zs), idx), (u, n - (k - 1))) j ∧
      zs.length = (pre ++ xs).length ∧ (k < n → zs = done ++ ys) ∧
      j ≤ (2 * c + 3) * n + 1 := by
  induction h generalizing pre done out n with
  | nil s =>
    have ho : out = [] := List.eq_nil_of_length_eq_zero room
    subst out
    simp only [List.append_nil, Nat.sub_self, Nat.sub_zero]
    exact ⟨s, done, pre.length, 1, .stop (by simp [writable]), same, fun _ => rfl, by omega⟩
  | @cons s t u i o xs ys k j hm ht ih =>
    by_cases hn : n = 0
    · subst n
      simp only [Nat.zero_sub]
      exact ⟨s, done ++ out, pre.length, 1, .stop (by simp [writable]),
        by rw [List.length_append, List.length_append, same, room], by intro h; omega, by omega⟩
    cases out with
    | nil => simp at room
    | cons v out =>
      have hg : writable (((pre ++ i :: xs, done ++ v :: out), pre.length), (s, n)) := by
        simp [writable, hn]
      obtain ⟨z, cost, hr, he, hc⟩ := clock.run hm n
      have hstep := writeOne_run pre xs done v out same hr
      by_cases hk : k < n
      · have hz := he hk
        subst z
        obtain ⟨w, zs, idx, tailCost, htail, size, answers, hbound⟩ :=
          ih (pre ++ [i]) (done ++ [o]) out (by simp [same]) (by simpa using room) (n - k - 1)
        simp only [List.append_assoc, List.singleton_append, List.length_append,
          List.length_singleton] at htail
        have hfuel : n - k - 1 - (j - 1) = n - (1 + k + j - 1) := by
          have hj : 0 < j := by cases ht <;> omega
          omega
        rw [hfuel] at htail
        rw [List.append_assoc done] at hstep
        refine ⟨w, zs, idx, 1 + (1 + (cost + 1)) + tailCost, .step hg hstep htail,
          by rw [List.append_assoc] at size; exact size, fun enough => ?_, ?_⟩
        · simpa using answers (by omega)
        rw [Nat.min_eq_right (Nat.le_of_lt hk)] at hc
        have hsplit : n = (k + 1) + (n - k - 1) := by omega
        have hpay : c * (k + 1) + 3 ≤ (2 * c + 3) * (k + 1) := by
          have h := Nat.mul_le_mul_right (k + 1) (show c + 3 ≤ 2 * c + 3 by omega)
          rw [Nat.add_mul] at h
          omega
        have hsum : (2 * c + 3) * n =
            (2 * c + 3) * (k + 1) + (2 * c + 3) * (n - k - 1) :=
          (congrArg (fun a => (2 * c + 3) * a) hsplit).trans (Nat.mul_add _ _ _)
        omega
      · have hzero : n - k - 1 = 0 := by omega
        rw [hzero] at hstep
        have hdry : n - (1 + k + j - 1) = 0 := by omega
        refine ⟨z.1, (done ++ [z.2]) ++ out, pre.length + 1, 1 + (1 + (cost + 1)) + 1,
          ?_, ?_, by intro h; omega, ?_⟩
        · rw [hdry]
          exact .step hg hstep (.stop (by simp [writable]))
        · simp only [List.length_append, List.length_cons, List.length_nil] at room ⊢
          omega
        rw [Nat.min_eq_left (by omega)] at hc
        have hle : c * (n + 1) ≤ 2 * c * n := by
          calc
            _ ≤ c * (2 * n) := Nat.mul_le_mul_left _ (by omega)
            _ = _ := by rw [← Nat.mul_assoc, Nat.mul_comm c 2]
        rw [Nat.add_mul]
        omega

/-- A trial has bounded cost regardless of success. On exhaustion the
public input and the length of the reply table are still available. -/
theorem Conversation.probeRows {p : Kernel (S × I) (S × O)}
    {q : Kernel ((S × I) × Nat) ((S × O) × Nat)} {c : Nat} (clock : Fuel p q c)
    {s t : S} {xs : List I} {ys : List O} {k : Nat} (h : Conversation p s xs t ys k)
    (out : List O) (room : out.length = xs.length) (n : Nat) :
    ∃ u zs j, (Kernel.probeRows q).run (((xs, out), s), n) (((xs, zs), u), n - k) j ∧
      zs.length = xs.length ∧ (k < n → zs = ys) ∧ j ≤ (2 * c + 3) * (n + 1) := by
  obtain ⟨u, zs, idx, j, hr, size, answers, hb⟩ :=
    writeMany clock h [] [] out rfl room n
  simp only [List.nil_append, List.length_nil] at hr size answers
  refine ⟨u, zs, 1 + (j + 1), ?_, size, answers, ?_⟩
  · refine ⟨(((xs, out), 0), (s, n)), 1, j + 1, ⟨rfl, rfl⟩,
      ⟨(((xs, zs), idx), (u, n - (k - 1))), j, 1, hr, ⟨?_, rfl⟩, rfl⟩, rfl⟩
    have hk : 0 < k := by cases h <;> omega
    change (((xs, zs), u), n - k) = (((xs, zs), u), n - (k - 1) - 1)
    congr 1
    omega
  · rw [Nat.mul_add, Nat.mul_one]
    omega

end Engine.Kernel

namespace Engine.Kernel.Buffered
variable {I O S T : Type} [Inhabited I]
  {rep : Reserve S T}
  {q : Kernel ((S × I) × Nat) ((S × O) × Nat)}
  {t : Kernel ((T × I) × Nat) ((T × O) × Nat)}
  {r v : Nat}

private abbrev reportRep (rep : Reserve S T) (I O : Type) :=
  (((Reserve.same (List I × List O)).prod rep).prod (Reserve.same Nat))

private abbrev cursorRep (rep : Reserve S T) (I O : Type) :=
  (Reserve.same ((List I × List O) × Nat)).prod (rep.prod (Reserve.same Nat))

/-- A capacity proof for one operation suffices for the whole trial.
The public input, output buffer and cursor are the same on both sides. -/
theorem probeRows (step : Buffered ((rep.prod (Reserve.same I)).prod (Reserve.same Nat))
    ((rep.prod (Reserve.same O)).prod (Reserve.same Nat)) q t r v) :
    Buffered (reportRep rep I O) (reportRep rep I O)
      (Kernel.probeRows q) (Kernel.probeRows t) r (max 1 v) := by
  let request := fun (U : Type) (x : ((List I × List O) × Nat) × U × Nat) =>
    (x.1, ((x.2.1, (x.1.1.1[x.1.2]?).getD default), x.2.2))
  let store := fun (U : Type) (x : ((List I × List O) × Nat) × (U × O) × Nat) =>
    (((x.1.1.1, x.1.1.2.set x.1.2 x.2.1.2), x.1.2 + 1), (x.2.1.1, x.2.2 - 1))
  let cursor := Reserve.same ((List I × List O) × Nat)
  let io := cursorRep rep I O
  let full := reportRep rep I O
  let input := cursor.prod ((rep.prod (Reserve.same I)).prod (Reserve.same Nat))
  let output := cursor.prod ((rep.prod (Reserve.same O)).prod (Reserve.same Nat))
  have ask := action io input (request S) (request T) 0 (by
    intro n a b h
    refine ⟨h.1, ⟨?_, ?_⟩, h.2.2⟩
    · exact rep.mono (Nat.le_add_left _ _) h.2.1
    · exact congrArg (fun z : (List I × List O) × Nat => (z.1.1[z.2]?).getD default) h.1)
  have reply := action output io (store S) (store T) 0 (by
    intro n a b h
    have h1 : b.1 = a.1 := h.1
    have h2 : b.2.1.2 = a.2.1.2 := h.2.1.2
    have h3 : b.2.2 = a.2.2 := h.2.2
    exact ⟨by
      change (store T b).1 = (store S a).1
      simp only [store, h1, h2],
      rep.mono (Nat.le_add_left _ _) h.2.1.1, congrArg (· - 1) h3⟩)
  have pop : max 1 (max 1 v) = max 1 v := Nat.max_eq_right (Nat.le_max_left 1 v)
  have body : Buffered io io (writeOne q) (writeOne t) r (max 1 v) := by
    have h := ask.thenDo ((step.second cursor).thenDo reply)
    simp only [Nat.zero_max, Nat.max_zero, Nat.max_comm v 1, pop] at h
    exact h
  have many := body.loop writable writable (by
    intro a b h
    have h1 : b.1 = a.1 := h.1
    have h2 : b.2.2 = a.2.2 := h.2.2
    simp only [writable, h1, h2])
  let beginAt := fun (U : Type) (x : ((List I × List O) × U) × Nat) =>
    ((x.1.1, 0), (x.1.2, x.2))
  let endAt := fun (U : Type) (x : ((List I × List O) × Nat) × U × Nat) =>
    ((x.1.1, x.2.1), x.2.2 - 1)
  have start := action full io (beginAt S) (beginAt T) 0 (by
    intro n a b h
    exact ⟨congrArg (fun z => (z,0)) h.1.1, rep.mono (Nat.le_add_left _ _) h.1.2, h.2⟩)
  have finish := action io full (endAt S) (endAt T) 0 (by
    intro n a b h
    exact ⟨⟨congrArg Prod.fst h.1, rep.mono (Nat.le_add_left _ _) h.2.1⟩,
      congrArg (· - 1) h.2.2⟩)
  have h := start.thenDo (many.thenDo finish)
  simp only [Nat.zero_max, Nat.max_zero, pop, Nat.max_eq_left (Nat.le_max_left 1 v)] at h
  exact h

end Engine.Kernel.Buffered
