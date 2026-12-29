import Engine.Pool
import Engine.Client
import Engine.Interaction

/-! Repeated choice from a changing collection. A user supplies the
initial items, how to process one item and which new items to add.
The order law, supplier and accounting are independent of those choices. -/

namespace Engine

variable {I A S B : Type}

namespace Pool

private abbrev Live (p : Pool A) (I S : Type) := p.State × I × S × List A

private def active (p : Pool A) (u : Live p I S) : Prop :=
  u.2.2.2.length ≠ 0 ∨ p.more u.1

private def load (p : Pool A) [Inhabited A] : Kernel (Live p I S) (Live p I S) :=
  (p.push.first (I × S × List A)).prepare
    (fun u => ((u.1,u.2.2.2.headD default), u.2.1,u.2.2.1,u.2.2.2.tail))

private def advance (p : Pool A) (step : I → S → A → Charged (S × List A)) :
    Kernel (Live p I S) (Live p I S) :=
  (p.pop.first (I × S × List A)).thenDo
    (Kernel.call (fun u => (u.1.1, u.2.1, (step u.2.1 u.2.2.1 u.1.2).value))
      (fun u => (step u.2.1 u.2.2.1 u.1.2).cost))

private def body (p : Pool A) [Inhabited A] (step : I → S → A → Charged (S × List A)) :=
  Kernel.branch (fun u => u.2.2.2.length ≠ 0) p.load (p.advance step)

/-- The staged items are loaded before the next selection. The caller
does not need to know how to enumerate or store the remaining items. -/
def drain (p : Pool A) [Inhabited A] (start : I → Charged (S × List A))
    (step : I → S → A → Charged (S × List A)) (finish : S → B) : Kernel I B :=
  let init := Kernel.call (fun i => (p.empty,i,(start i).value)) (fun i => (start i).cost)
  (init.thenDo (Kernel.loop p.active (p.body step))).map (fun x => finish x.2.2.1)

end Pool

/-- One step is funded when the bank pays for the step and its price
covers the new items. Future selections are prepaid automatically. -/
def Issued (bank : S → Nat) (s : S) (t : Charged (S × List A)) : Prop :=
  t.cost + bank t.value.1 ≤ bank s ∧ t.value.2.length ≤ t.cost

theorem Issued.skip {bank : S → Nat} {s : S} : Issued (A := A) bank s (.free (s,[])) :=
  ⟨by simp, le_rfl⟩

theorem Issued.map {R : Type} {bank : S → Nat} {s t : S} {items : List R} {f : R → A}
    (paid : bank s = items.length + bank t) :
    Issued bank s ⟨(t, items.map f), items.length⟩ := ⟨paid.ge, by simp⟩

variable [Inhabited A]

/-- Independently choose an order criterion and a budget per operation. -/
def schedule (prefer : A → A → Prop) (rate : Nat → Nat) (start : I → Charged (S × List A))
    (step : I → S → A → Charged (S × List A)) (finish : S → B) :
    Client (fun p : Pool A => p.Supports prefer rate) I B :=
  ⟨fun p => p.drain start step finish⟩

namespace schedule
variable {prefer : A → A → Prop} {rate : Nat → Nat}
    {start : I → Charged (S × List A)} {step : I → S → A → Charged (S × List A)}
    {finish : S → B} {goal : I → B → Prop} {valid : I → Prop} {allowance : I → Nat}

/-- Only the inserted items incur the supplier's price. Work done
before the first insertion is charged once. -/
def estimate (rate : Nat → Nat) (start : I → Charged (S × List A)) (allowance : I → Nat) :
    I → Nat := fun i =>
  let count := (start i).value.2.length + allowance i
  (start i).cost + count * (rate count + 1)

private def credit (price bank queued pending : Nat) : Nat :=
  (price + 3) * (2 * bank + queued + 2 * pending) + bank

private theorem load_paid (price bank queued pending : Nat) :
    1 + (1 + (1 + price)) + credit price bank (queued+1) pending ≤
      credit price bank queued (pending+1) := by
  unfold credit
  rw [show 2 * bank + queued + 2 * (pending + 1) =
    2 * bank + (queued + 1) + 2 * pending + 1 by omega, Nat.mul_succ]
  omega

private theorem step_paid (price bank queued next pending cost : Nat)
    (paid : cost + next ≤ bank) (issued : pending ≤ cost) :
    1 + (1 + (price + (cost + 1))) + credit price next queued pending ≤
      credit price bank (queued+1) 0 := by
  have h := Nat.mul_le_mul_left (price + 3)
    (show 2 * next + queued + 2 * pending + 1 ≤ 2 * bank + (queued + 1) + 2 * 0 by omega)
  rw [Nat.mul_succ] at h
  unfold credit
  omega

private theorem total_paid (c build seed allowance init r : Nat) (h : init ≤ allowance) :
    let n := seed + allowance
    (build + 1) + (credit (c * (r + 1)) init 0 seed + 1) + 1 ≤
      (2*c + 10) * (build + n * (r + 1) + 1) := by
  let n := seed + allowance
  let t := build + n * (r + 1) + 1
  have hn : n ≤ n * (r+1) := Nat.le_mul_of_pos_right n (by omega)
  have hq : n * (r + 1) ≤ t := by unfold t; omega
  have hcap := Nat.mul_le_mul_left (c * (r+1) + 3)
    (show 2 * init + 0 + 2 * seed ≤ 2 * n by unfold n; omega)
  have scale : c * (r+1) * (2 * n) = (2*c) * (n * (r+1)) := by ac_rfl
  rw [Nat.add_mul _ _ (2 * n), scale] at hcap
  have paid := Nat.mul_le_mul_left (2*c) hq
  change build + 1 + (credit _ _ _ _ + 1) + 1 ≤ (2*c + 10) * t
  rw [Nat.add_mul]
  unfold credit
  have hinit : init ≤ n := by unfold n; omega
  unfold t at paid ⊢
  omega


/-- Prove a scheduling loop by reasoning about one selected item.
Permutation invariance is the only obligation concerning storage order.
A batch is logically appended to the items already waiting. -/
theorem fundedFor (inv : I → S → List A → Prop) (bank : I → S → Nat)
    (initial : ∀ i, valid i →
      inv i (start i).value.1 (start i).value.2 ∧ bank i (start i).value.1 ≤ allowance i)
    (shuffle : ∀ i s xs ys, inv i s xs → xs.Perm ys → inv i s ys)
    (move : ∀ i, valid i → ∀ s a rest, inv i s (a :: rest) →
      (∀ b ∈ rest, prefer a b) →
      let t := step i s a
      inv i t.value.1 (rest ++ t.value.2) ∧ Issued (bank i) s t)
    (done : ∀ i, valid i → ∀ s, inv i s [] → goal i (finish s)) :
    (schedule prefer rate start step finish).RunsFor valid goal
      (estimate rate start allowance) := by
  rintro p ⟨c,⟨ops⟩⟩
  refine ⟨2*c + 10, ?_⟩
  rintro i _ ⟨rfl,hi⟩
  let n := (start i).value.2.length + allowance i
  let price := c * (rate n + 1)
  let live (u : Pool.Live p I S) (xs : List A) : Prop :=
    u.2.1 = i ∧ ops.rep u.1 xs ∧ inv i u.2.2.1 (xs ++ u.2.2.2) ∧
    bank i u.2.2.1 + xs.length + u.2.2.2.length ≤ n
  let remaining (u : Pool.Live p I S) (xs : List A) :=
    credit price (bank i u.2.2.1) xs.length u.2.2.2.length
  obtain ⟨hstart, hbank⟩ := initial i hi
  have init : live (p.empty,i,(start i).value) [] := by
    refine ⟨rfl,ops.seed,hstart,?_⟩
    dsimp [n]
    omega
  have progress : ∀ u xs, live u xs → p.active u → ∃ v ys k,
      (p.body step).run u v k ∧ live v ys ∧ 1 + k + remaining v ys ≤ remaining u xs := by
    rintro ⟨d,j,s,batch⟩ xs ⟨he,hr,hv,hn⟩ hg
    change j = i at he
    subst j
    dsimp only at hr hv hn
    cases batch with
    | cons a rest =>
      obtain ⟨next,k,hk,rep,le⟩ := ops.add d xs a n hr (by omega)
      refine ⟨(next,i,s,rest), a :: xs, 1 + (1 + k), ?_, ?_, ?_⟩
      · exact Or.inl ⟨Nat.succ_ne_zero _, _, ⟨((d,a),i,s,rest), 1,k, ⟨rfl,rfl⟩, ⟨hk,rfl⟩,rfl⟩,rfl⟩
      · refine ⟨rfl,rep,shuffle i s _ _ hv List.perm_middle,?_⟩
        simp only [List.length_cons] at hn ⊢
        omega
      · change k ≤ price at le
        change 1 + (1 + (1 + k)) + credit price (bank i s) (xs.length + 1) rest.length ≤
          credit price (bank i s) xs.length (rest.length + 1)
        exact le_trans (by omega) (load_paid price (bank i s) xs.length rest.length)
    | nil =>
      have hne := (ops.ready d xs hr).mp (hg.resolve_left (not_not.mpr rfl))
      obtain ⟨⟨next,a⟩, k, hk, ⟨rest, perm, low, rep⟩, le⟩ := ops.take d xs n hr (by omega) hne
      simp only [List.append_nil] at hv
      obtain ⟨ok,paid,issued⟩ := move i hi s a rest (shuffle i s _ _ hv perm) low
      let t := step i s a
      have len : xs.length = rest.length + 1 := perm.length_eq
      refine ⟨(next,i,t.value), rest, 1 + (k + (t.cost + 1)), ?_, ?_, ?_⟩
      · exact Or.inr ⟨not_not.mpr rfl, _, ⟨((next,a),i,s,[]), k,t.cost+1, ⟨hk,rfl⟩,
          ⟨rfl,rfl⟩,rfl⟩,rfl⟩
      · refine ⟨rfl,rep,ok,?_⟩
        change bank i (step i s a).value.1 + rest.length + (step i s a).value.2.length ≤ n
        omega
      · change k ≤ price at le
        change 1 + (1 + (k + (t.cost + 1))) + credit price (bank i t.value.1) rest.length
            t.value.2.length ≤ credit price (bank i s) xs.length 0
        rw [len]
        exact le_trans (by omega) (step_paid price (bank i s) rest.length
          (bank i t.value.1) t.value.2.length t.cost paid issued)
  obtain ⟨⟨d,j,s,batch⟩,k,hr,⟨stop,xs,_,hp,hv,_⟩,hle⟩ :=
    Kernel.meets_loop_with_witness live remaining progress init
  have empty : batch = [] := List.eq_nil_of_length_eq_zero
    (not_not.mp (fun h => stop (Or.inl h)))
  have noMore : xs = [] := not_not.mp (fun h => stop (Or.inr ((ops.ready _ _ hp).mpr h)))
  subst batch xs
  refine ⟨finish s, ( (start i).cost + 1 + k) + 1,
    ⟨(d,j,s,[]), _, 1, ⟨(p.empty,i,(start i).value), _, k, ⟨rfl,rfl⟩, hr,rfl⟩,⟨rfl,rfl⟩,rfl⟩,
      done i hi s hv, ?_⟩
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left hle _) _)
    (total_paid c _ _ _ _ (rate n) hbank)

/-- The same rule for an unrestricted input type. -/
theorem fundedAll (inv : I → S → List A → Prop) (bank : I → S → Nat)
    (initial : ∀ i, inv i (start i).value.1 (start i).value.2 ∧
      bank i (start i).value.1 ≤ allowance i)
    (shuffle : ∀ i s xs ys, inv i s xs → xs.Perm ys → inv i s ys)
    (move : ∀ i s a rest, inv i s (a :: rest) → (∀ b ∈ rest, prefer a b) →
      let t := step i s a
      inv i t.value.1 (rest ++ t.value.2) ∧ Issued (bank i) s t)
    (done : ∀ i s, inv i s [] → goal i (finish s)) :
    (schedule prefer rate start step finish).RunsIn goal (estimate rate start allowance) :=
  (fundedFor (valid := fun _ => True) inv bank (fun i _ => initial i) shuffle
    (fun i _ => move i) (fun i _ => done i)).total

end schedule

/-- A client requiring minimum-priority selection with logarithmic fees. -/
abbrev prioritize (key : A → Nat) := @schedule I A S B _ (Pool.byKey key) Nat.log2

end Engine
