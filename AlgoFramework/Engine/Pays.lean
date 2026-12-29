import Engine.Interaction
import Engine.WorkEstimate
import Mathlib.Logic.Relation

/-! A local cost theorem can describe the logical state an author cares
about without making it part of a program. The two assertions on either
side of a call also say how much credit is stored there. In particular
a caller need not know which private field encodes that credit. -/
namespace Engine.Kernel
variable {X Y A B C : Type}

/-- A successful operation with a uniform bound over all logical
contexts. The input credit is available once and any credit promised
to the next operation is actually paid for. -/
def Pays (p : Kernel A B) (P : X → A → Nat → Prop) (Q : X → B → Nat → Prop)
    (cost : X → Nat) : Prop :=
  ∃ K : Nat, ∀ x a k, P x a k → ∃ b j l, p.run a b j ∧ Q x b l ∧
    j + l ≤ k + K * (cost x + 1)

/-- Strengthen the witness loop rule to retain the terminal potential.
It can be used by a subsequent call. -/
theorem loop_residual {g : A → Prop} {body : Kernel A A}
    (I : A → X → Prop) (potential : A → X → Nat)
    (step : ∀ a x, I a x → g a → ∃ b y j, body.run a b j ∧ I b y ∧
      1 + j + potential b y ≤ potential a x)
    {a : A} {x : X} (initial : I a x) :
    ∃ b y n, (Kernel.loop g body).run a b n ∧ ¬ g b ∧ I b y ∧
      n + potential b y ≤ potential a x + 1 := by
  by_cases hg : g a
  · obtain ⟨b, y, j, hr, hi, hp⟩ := step a x initial hg
    have hd : potential b y < potential a x := by omega
    obtain ⟨c, z, k, tail, hc, hz, hk⟩ := loop_residual I potential step hi
    exact ⟨c, z, 1 + j + k, Repeat.step hg hr tail, hc, hz, by omega⟩
  · exact ⟨a, x, 1, Repeat.stop hg, hg, initial, by omega⟩
termination_by potential a x

namespace Pays
variable {p q : Kernel A B} {P : X → A → Nat → Prop} {Q : X → B → Nat → Prop}
  {R : X → C → Nat → Prop} {cost time : X → Nat}

/-- Compose two proofs with exactly the same intermediate assertion.
The credit held at that cut cancels. -/
theorem thenDo {r : Kernel B C} (h : p.Pays P Q cost) (next : r.Pays Q R time) :
    (p.thenDo r).Pays P R (fun x => cost x + time x) := by
  obtain ⟨K, hk⟩ := h
  obtain ⟨L, hl⟩ := next
  refine ⟨K + L, ?_⟩
  intro x a k ha
  obtain ⟨b, i, l, hp, hb, hi⟩ := hk x a k ha
  obtain ⟨c, j, m, hr, hc, hj⟩ := hl x b l hb
  refine ⟨c, i + j, m, ⟨b, i, j, hp, hr, rfl⟩, hc, ?_⟩
  have left := Nat.mul_le_mul_left K (show cost x + 1 ≤ cost x + time x + 1 by omega)
  have right := Nat.mul_le_mul_left L (show time x + 1 ≤ cost x + time x + 1 by omega)
  dsimp only
  rw [Nat.add_mul]
  omega

/-- Supply the subroutine's context from the caller's assertion. It can
depend on information available only in a proof, including a history.
Unspent credit passes through the call. -/
theorem use {U : Y → A → Nat → Prop} {V : Y → B → Nat → Prop} {charge : Y → Nat}
    (h : p.Pays P Q cost)
    (link : ∀ y a k, U y a k → ∃ x i, P x a i ∧ i ≤ k ∧ cost x ≤ charge y ∧
      ∀ b j, Q x b j → ∃ l, V y b l ∧ l ≤ j + (k - i)) :
    p.Pays U V charge := by
  obtain ⟨K, hk⟩ := h
  refine ⟨K, ?_⟩
  intro y a k hu
  obtain ⟨x, i, ha, hi, hc, post⟩ := link y a k hu
  obtain ⟨b, n, j, hp, hb, hn⟩ := hk x a i ha
  obtain ⟨l, hv, hl⟩ := post b j hb
  have he := Nat.mul_le_mul_left K (Nat.add_le_add_right hc 1)
  exact ⟨b, n, l, hp, hv, by omega⟩

theorem within (h : p.Pays P Q cost) (le : Dominated cost time) :
    p.Pays P Q time := by
  obtain ⟨K, hk⟩ := h
  obtain ⟨L, hl⟩ := le
  refine ⟨K * (L + 1), fun x a i ha => ?_⟩
  obtain ⟨b, n, j, hp, hb, hn⟩ := hk x a i ha
  refine ⟨b, n, j, hp, hb, Nat.le_trans hn (Nat.add_le_add_left ?_ i)⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  have := hl x
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Either path may use the whole initial credit. The guard itself is
constant work, so joining paths takes the maximum of the two prices. -/
theorem branch (g : A → Prop)
    (yes : p.Pays (fun x a k => P x a k ∧ g a) Q cost)
    (no : q.Pays (fun x a k => P x a k ∧ ¬ g a) Q time) :
    (Kernel.branch g p q).Pays P Q (fun x => max (cost x) (time x)) := by
  obtain ⟨K, hk⟩ := yes
  obtain ⟨L, hl⟩ := no
  refine ⟨K + L + 1, ?_⟩
  intro x a k ha
  have pay {b m j} (hb : Q x b m) (hr : (Kernel.branch g p q).run a b (1 + j))
      (hj : j + m ≤ k + K * (cost x + 1) + L * (time x + 1)) :
      ∃ b j m, (Kernel.branch g p q).run a b j ∧ Q x b m ∧
        j + m ≤ k + (K + L + 1) * (max (cost x) (time x) + 1) := by
    have left := Nat.mul_le_mul_left K
      (Nat.add_le_add_right (Nat.le_max_left (cost x) (time x)) 1)
    have right := Nat.mul_le_mul_left L
      (Nat.add_le_add_right (Nat.le_max_right (cost x) (time x)) 1)
    exact ⟨b, 1 + j, m, hr, hb, by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega⟩
  by_cases hg : g a
  · obtain ⟨b, j, m, hr, hb, hj⟩ := hk x a k ⟨ha, hg⟩
    exact pay hb (Or.inl ⟨hg, j, hr, rfl⟩) (by omega)
  · obtain ⟨b, j, m, hr, hb, hj⟩ := hl x a k ⟨ha, hg⟩
    exact pay hb (Or.inr ⟨hg, j, hr, rfl⟩) (by omega)

/-- The logical state changes along a relation chosen by the caller. A
strict rank drop pays for control and bounds the cost of a full body
call. The actual run and the changing witness stay private. -/
theorem loop {body : Kernel A A} (g : A → Prop)
    (next : X → X → Prop) (rank : X → Nat)
    (step : body.Pays (fun x a i => P x a i ∧ g a)
      (fun x b j => ∃ y, next x y ∧ P y b j) cost)
    (progress : ∀ x y, next x y → rank y < rank x ∧ cost x + rank y ≤ rank x) :
    (Kernel.loop g body).Pays P
      (fun x b j => ¬ g b ∧ ∃ y, Relation.ReflTransGen next x y ∧ P y b j) rank := by
  obtain ⟨K, hk⟩ := step
  let L := K + (K + 1)
  refine ⟨L, ?_⟩
  intro x a i ha
  let I := fun s (w : X × Nat) => Relation.ReflTransGen next x w.1 ∧ P w.1 s w.2
  let potential := fun (_ : A) (w : X × Nat) => w.2 + L * rank w.1
  have move : ∀ s w, I s w → g s → ∃ t v n,
      body.run s t n ∧ I t v ∧ 1 + n + potential t v ≤ potential s w := by
    rintro s ⟨y, j⟩ ⟨path, hy⟩ hg
    obtain ⟨t, n, k, hr, ⟨z, hz, hp⟩, hn⟩ := hk y s j ⟨hy, hg⟩
    refine ⟨t, (z, k), n, hr, ⟨path.tail hz, hp⟩, ?_⟩
    obtain ⟨hd, hc⟩ := progress y z hz
    have work := Nat.mul_le_mul_left K hc
    have control := Nat.mul_le_mul_left (K + 1) (Nat.succ_le_of_lt hd)
    rw [Nat.mul_add] at work
    rw [Nat.mul_succ] at control hn
    change 1 + n + (k + L * rank z) ≤ j + L * rank y
    dsimp only [L]
    rw [Nat.add_mul, Nat.add_mul _ _ (rank y)]
    omega
  obtain ⟨b, ⟨y, j⟩, n, hr, hg, ⟨path, hy⟩, hn⟩ :=
    loop_residual I potential move (a := a) (x := (x, i)) ⟨.refl, ha⟩
  refine ⟨b, n, j, hr, ⟨hg, y, path, hy⟩, ?_⟩
  change n + (j + L * rank y) ≤ i + L * rank x + 1 at hn
  have : 0 < L := by dsimp [L]; omega
  rw [Nat.mul_succ]
  omega

end Pays
end Engine.Kernel
